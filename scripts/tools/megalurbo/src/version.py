"""macOS dependency guard for one owner of a prepared, trusted worktree.

Arm before using the inputs, check both sides of each request, and discard
the owner on failure. Like stat(), this does not fence uncoordinated writers
(e.g. dirty mmap pages or a missing file briefly created and removed).
"""
import errno
import os
import resource
import select
import stat


def _stamp(s):
    identity = s.st_dev, s.st_ino, s.st_mode
    # Changing another directory entry is not a change to this path.
    if stat.S_ISDIR(s.st_mode):
        return identity
    return (*identity, s.st_ctime_ns, s.st_mtime_ns, s.st_size)


class Guard:
    def __init__(self, paths):
        # Reserve descriptors for the owner and its subprocesses. Never raise
        # limits. Check the excess with lstat if the closure outgrows the budget.
        soft, _ = resource.getrlimit(resource.RLIMIT_NOFILE)
        self._budget = min(50_000, max(0, soft - 256))
        self._fds = {}
        self._dirs = set()
        self._nodes = {}
        self._missing = {}
        self._overflow = {}
        self._queue = select.kqueue()
        self.extend(paths)

    @property
    def watched(self):
        """Distinct tracked paths, including symlinks and ancestor directories."""
        return len(self._nodes)

    def extend(self, paths):
        """Add dependencies in place. Never revive a stale guard."""
        if self._queue is None:
            raise OSError(errno.ESTALE, "Dependency guard is closed")
        try:
            cwd = os.getcwd()
            for path in paths:
                name = os.path.join(cwd, os.fspath(path))
                self._arm(name, name)
        except BaseException:
            self.close()
            raise

    def _watch(self, path):
        if len(self._fds) < self._budget:
            # O_SYMLINK opens the link itself, not its potentially moving target.
            fd = os.open(path, os.O_EVTONLY | os.O_SYMLINK | os.O_NONBLOCK)
            self._fds[fd] = None
            s = os.fstat(fd)
            self._fds[fd] = _stamp(s)
            mask = (select.KQ_NOTE_DELETE | select.KQ_NOTE_REVOKE | select.KQ_NOTE_RENAME |
                    select.KQ_NOTE_ATTRIB | select.KQ_NOTE_WRITE)
            if stat.S_ISDIR(s.st_mode):
                self._dirs.add(fd)
            else:
                mask |= select.KQ_NOTE_EXTEND | select.KQ_NOTE_LINK
            change = select.kevent(fd, filter=select.KQ_FILTER_VNODE, fflags=mask,
                                   flags=select.KQ_EV_ADD | select.KQ_EV_CLEAR)
            self._queue.control([change], 0, 0)
            try:
                same = _stamp(s) == _stamp(os.lstat(path))
            except FileNotFoundError:
                same = False
            if not same:
                raise OSError(errno.ESTALE, "Dependency moved during registration", path)
        else:
            fd = -1
            s = os.lstat(path)
            self._overflow[path] = _stamp(s)
        if stat.S_ISLNK(s.st_mode):
            return os.path.join(os.path.dirname(path), os.readlink(path))
        if not (stat.S_ISREG(s.st_mode) or stat.S_ISDIR(s.st_mode)):
            raise OSError(errno.EINVAL, "Unexpected dependency type", path)
        return fd

    def _arm(self, path, target, hops=0):
        # Keep lexical ancestors: resolving a path up front loses symlink
        # retargets and renames of enclosing directories.
        if path not in self._nodes:
            parent = os.path.dirname(path)
            if parent != path:
                directory = self._arm(parent, target, hops)
                if directory is None:
                    return None
            try:
                self._nodes[path] = self._watch(path)
            except FileNotFoundError:
                if parent == path:
                    raise
                self._missing.setdefault(directory, set()).add(target)
                return None
        node = self._nodes[path]
        if isinstance(node, str):
            if hops >= 32:
                raise OSError(errno.ELOOP, "Symlink loop", path)
            return self._arm(node, target, hops + 1)
        return node

    def valid(self):
        if self._queue is None:
            return False
        try:
            # One event per registered vnode. Executing or mapping files on
            # macOS can raise ATTRIB alone without a relevant metadata change.
            changed = {-1}
            for e in self._queue.control([], len(self._fds) + 1, 0):
                mask = e.fflags
                if mask & select.KQ_NOTE_ATTRIB and _stamp(os.fstat(e.ident)) == self._fds[e.ident]:
                    mask &= ~select.KQ_NOTE_ATTRIB
                if e.ident in self._dirs:
                    changed.add(e.ident)
                    mask &= ~(select.KQ_NOTE_WRITE | select.KQ_NOTE_LINK | select.KQ_NOTE_EXTEND)
                if mask or e.flags & (select.KQ_EV_ERROR | select.KQ_EV_EOF):
                    self.close()
                    return False
            for path, saved in self._overflow.items():
                if _stamp(os.lstat(path)) != saved:
                    self.close()
                    return False
            # New intermediate directories move the watch closer to a missing
            # import. Unrelated siblings do not force a session restart.
            for directory in changed:
                for target in self._missing.pop(directory, ()):
                    if self._arm(target, target) is not None:
                        self.close()
                        return False
            return True
        except OSError:
            self.close()
            return False

    def close(self):
        if self._queue is not None:
            self._queue.close()
            self._queue = None
            for fd in self._fds:
                os.close(fd)
            self._fds.clear()
            self._nodes.clear()
            self._missing.clear()
            self._overflow.clear()
            self._dirs.clear()
