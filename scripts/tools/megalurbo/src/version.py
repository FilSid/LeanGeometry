"""Invalidate the current Lean environment when prepared inputs change.

Register lexical ancestors, links, targets and absent imports. Check both
sides of each request. The checkout still needs a single coordinated writer.
Metadata polling alone cannot detect every transient change between checks.
"""
import errno
import os
import resource
import select
import stat
import struct
import sys


def _stamp(s):
    identity = s.st_dev, s.st_ino, s.st_mode
    if stat.S_ISDIR(s.st_mode):
        return identity
    return (*identity, s.st_ctime_ns, s.st_mtime_ns, s.st_size)


class Kqueue:
    def __init__(self):
        soft, _ = resource.getrlimit(resource.RLIMIT_NOFILE)
        self.limit = min(50_000, max(0, soft - 256))
        self.queue = select.kqueue()
        self.fds = {}
        self.dirs = set()

    def watch(self, path, s):
        if len(self.fds) >= self.limit:
            return -1
        fd = os.open(path, os.O_EVTONLY | os.O_SYMLINK | os.O_NONBLOCK)
        self.fds[fd] = _stamp(s)
        if _stamp(os.fstat(fd)) != self.fds[fd]:
            raise OSError(errno.ESTALE, 'Dependency moved during registration', path)
        mask = (select.KQ_NOTE_DELETE | select.KQ_NOTE_REVOKE | select.KQ_NOTE_RENAME |
                select.KQ_NOTE_ATTRIB | select.KQ_NOTE_WRITE)
        if stat.S_ISDIR(s.st_mode):
            self.dirs.add(fd)
        else:
            mask |= select.KQ_NOTE_EXTEND | select.KQ_NOTE_LINK
        change = select.kevent(fd, filter=select.KQ_FILTER_VNODE, fflags=mask,
                               flags=select.KQ_EV_ADD | select.KQ_EV_CLEAR)
        self.queue.control([change], 0, 0)
        return fd

    def changes(self):
        changed = set()
        for e in self.queue.control([], len(self.fds) + 1, 0):
            mask = e.fflags
            # Mapping executables on macOS can raise ATTRIB without a change.
            if mask & select.KQ_NOTE_ATTRIB and _stamp(os.fstat(e.ident)) == self.fds[e.ident]:
                mask &= ~select.KQ_NOTE_ATTRIB
            if e.ident in self.dirs:
                changed.add(e.ident)
                mask &= ~(select.KQ_NOTE_WRITE | select.KQ_NOTE_LINK | select.KQ_NOTE_EXTEND)
            if mask or e.flags & (select.KQ_EV_ERROR | select.KQ_EV_EOF):
                raise OSError(errno.ESTALE, 'Dependency changed')
        return changed

    def close(self):
        self.queue.close()
        for fd in self.fds:
            os.close(fd)


class Inotify:
    # Linux sys/inotify.h. No watch removal or descriptor reuse within a
    # generation. Losing any watch or overflowing the queue retires it.
    EVENT = struct.Struct('=iIII')
    MODIFY, ATTRIB = 0x02, 0x04
    MOVED_TO, CREATE = 0x80, 0x100
    DELETE_SELF, MOVE_SELF = 0x400, 0x800
    DONT_FOLLOW = 0x02000000

    def __init__(self):
        import ctypes
        libc = ctypes.CDLL(None, use_errno=True)
        self.error = ctypes.get_errno
        self.add = libc.inotify_add_watch
        self.add.argtypes = (ctypes.c_int, ctypes.c_char_p, ctypes.c_uint32)
        self.fd = libc.inotify_init1(os.O_NONBLOCK | os.O_CLOEXEC)
        if self.fd < 0:
            raise OSError(self.error(), 'Cannot open inotify')

    def watch(self, path, s):
        mask = self.DELETE_SELF | self.MOVE_SELF | self.ATTRIB | self.DONT_FOLLOW
        # Existing files are watched by inode, including writes via hard links.
        # Child names only prompt a recheck of previously absent dependencies.
        mask |= self.CREATE | self.MOVED_TO if stat.S_ISDIR(s.st_mode) else self.MODIFY
        wd = self.add(self.fd, os.fsencode(path), mask)
        if wd < 0:
            error = self.error()
            if error == errno.ENOSPC:  # user watch limit
                return -1
            raise OSError(error, 'Cannot watch dependency', path)
        return wd

    def changes(self):
        changed = set()
        while True:
            try:
                data = os.read(self.fd, 65536)
            except BlockingIOError:
                return changed
            pos = 0
            while pos < len(data):
                wd, mask, _, length = self.EVENT.unpack_from(data, pos)
                pos += self.EVENT.size + length
                # Self events include unlink, rename, writes, IN_IGNORED and
                # IN_UNMOUNT. IN_Q_OVERFLOW has no name and wd == -1.
                if wd < 0 or not length:
                    raise OSError(errno.ESTALE, 'Dependency changed or watch lost')
                changed.add(wd)

    def close(self):
        os.close(self.fd)


def monitor():
    if sys.platform == 'darwin':
        return Kqueue()
    if sys.platform == 'linux':
        try:
            return Inotify()
        except OSError as exc:
            if exc.errno not in (errno.ENOSYS, errno.EMFILE, errno.EPERM):
                raise
    return None


class Guard:
    def __init__(self, paths):
        self._events = monitor()
        self._closed = False
        self._nodes = {}
        self._missing = {}
        self._poll = {}
        self.extend(paths)

    @property
    def watched(self):
        return len(self._nodes)

    def extend(self, paths):
        if self._closed:
            raise OSError(errno.ESTALE, 'Dependency guard is closed')
        try:
            cwd = os.getcwd()
            for path in paths:
                name = os.path.join(cwd, os.fspath(path))
                self._arm(name, name)
        except BaseException:
            self.close()
            raise

    def _watch(self, path, s):
        if not (stat.S_ISLNK(s.st_mode) or stat.S_ISREG(s.st_mode) or stat.S_ISDIR(s.st_mode)):
            raise OSError(errno.EINVAL, 'Unexpected dependency type', path)
        wd = self._events.watch(path, s) if self._events else -1
        link = os.readlink(path) if stat.S_ISLNK(s.st_mode) else None
        if wd == -1:
            self._poll[path] = _stamp(s)
        if _stamp(s) != _stamp(os.lstat(path)):
            raise OSError(errno.ESTALE, 'Dependency moved during registration', path)
        return os.path.join(os.path.dirname(path), link) if link is not None else wd

    def _arm(self, path, target, hops=0):
        # Resolving a path up front loses symlink retargets and ancestor moves.
        if path not in self._nodes:
            parent = os.path.dirname(path)
            if parent != path:
                directory = self._arm(parent, target, hops)
                if directory is None:
                    return None
            try:
                s = os.lstat(path)
            except FileNotFoundError:
                if parent == path:
                    raise
                self._missing.setdefault(directory, set()).add(target)
                return None
            self._nodes[path] = self._watch(path, s)
        node = self._nodes[path]
        if isinstance(node, str):
            if hops >= 32:
                raise OSError(errno.ELOOP, 'Symlink loop', path)
            return self._arm(node, target, hops + 1)
        return node

    def valid(self):
        if self._closed:
            return False
        try:
            changed = self._events.changes() if self._events else set()
            for path, saved in self._poll.items():
                if _stamp(os.lstat(path)) != saved:
                    self.close()
                    return False
            # Move the watch closer when an intermediate directory appears.
            for directory in changed | {-1}:
                for target in self._missing.pop(directory, ()):
                    if self._arm(target, target) is not None:
                        self.close()
                        return False
            return True
        except OSError:
            self.close()
            return False

    def close(self):
        if not self._closed:
            self._closed = True
            if self._events:
                self._events.close()
            self._nodes.clear()
            self._missing.clear()
            self._poll.clear()
