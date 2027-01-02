"""A foreground owner for one prepared, trusted project on macOS or Linux."""
from concurrent.futures import ThreadPoolExecutor
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import tempfile
import tomllib
import time
import uuid

import beam
import interface
import position
from version import Guard


class Changed(Exception):
    pass


def stamp(path):
    m = path.stat()
    return m.st_dev, m.st_ino, m.st_ctime_ns, m.st_size


def config(root):
    return [root/n for n in ('lean-toolchain', 'lakefile.toml', 'lakefile.lean', 'lake-manifest.json')]


def dependencies(records, tools, lake_path):
    """Follow real compiled imports, not an optional index or an old setup file."""
    cwd = Path.cwd()
    paths = config(cwd) + [tools]
    search = {Path(s) for paths in (os.environ.get('LEAN_PATH', ''), lake_path)
              for s in paths.split(os.pathsep) if s}
    builtin = tools.parent/'lib/lean'
    prefixes = set()
    source_dirs = {}
    for prefix, obj in records:
        obj = os.path.join(cwd, obj)
        stem = obj.removesuffix('.olean')
        if stem == obj:
            raise ValueError('unexpected compiled module path')
        paths.extend(stem+s for s in ('.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig'))
        if prefix not in prefixes:
            prefixes.add(prefix)
            # Earlier search roots can shadow the selected package.
            for root in [*search, builtin, Path('.lake/build/lib/lean')]:
                paths.extend((root/prefix, root/(prefix+'.olean')))
        if '/.lake/build/lib/lean/' not in stem:
            paths.append(stem+'.lean')
            continue
        base, relative = stem.rsplit('/.lake/build/lib/lean/', 1)
        if base not in source_dirs:
            lake = Path(base)/'lakefile.toml'
            cfg = tomllib.loads(lake.read_text()) if lake.is_file() else {}
            src = Path(base)/cfg.get('srcDir', '.')
            source_dirs[base] = {src, *(src/lib['srcDir'] for lib in cfg.get('lean_lib', [])
                                         if 'srcDir' in lib)}
        paths.extend(root/(relative+'.lean') for root in source_dirs[base])
    for base in source_dirs:
        paths.extend(config(Path(base)))
    return paths


def difference(old, items):
    # Exact matches including ranges. Identical duplicates count separately.
    def key(item):
        return json.dumps({k: v for k, v in item.items() if k != 'version'}, sort_keys=True)
    unmatched = {}
    for item in reversed(old):
        unmatched.setdefault(key(item), []).append(item)
    retained, added = [], []
    for index, item in enumerate(items):
        pending = unmatched.get(key(item))
        if pending:
            pending.pop()
            retained.append(index)
        else:
            added.append(index)
    removed = [item for group in unmatched.values() for item in group]
    return dict(added=added, removed=removed, retained=retained)


def declaration_at(symbols, pos):
    def point(p):
        return p['line'], p['character']
    for symbol in symbols:
        span = symbol['range']
        if point(span['start']) <= point(pos) < point(span['end']):
            return declaration_at(symbol.get('children', []), pos) or symbol['name']
    return None


def finish(proc):
    if proc is None:
        return
    proc.stdin.close()
    proc.stdout.close()
    try:
        proc.wait(timeout=20)
    except sp.TimeoutExpired:
        proc.kill()
        proc.wait()


class Context:
    def __init__(self, tools, work, probe):
        self.tools, self.work = tools, work
        self.compiler = self.binaries()
        self.stale = False
        self.probe = work/'Imports.lean'
        self.probe.write_text(probe)
        self.guard = self.mcp = self.lookup = self.tmp = None
        self.file = self.key = None

    def close(self):
        if self.guard:
            self.guard.close()
            self.guard = None
        if self.mcp:
            try:
                beam.tool('lean_drop_workspace')
            except (OSError, ValueError, EOFError, KeyError):
                pass
            finish(self.mcp)
            self.mcp = None
        finish(self.lookup)
        if self.tmp:
            self.tmp.cleanup()
        self.lookup = self.tmp = self.file = self.key = None

    def binaries(self):
        # macOS can send NOTE_ATTRIB on executable launch without changing
        # the executable. Compare actual identity, size and ctime directly.
        return [stamp(self.tools/n) for n in ('lean', 'lake', 'lean-beam-mcp')]

    def verify(self):
        if self.stale or self.binaries() != self.compiler or (self.guard and not self.guard.valid()):
            self.stale = True
            raise Changed('dependency changed; rebuild the prepared view and restart the owner')

    def arm(self, started, source, lake_path):
        file = self.work/'Header.lean'
        file.write_bytes(source)
        probe = sp.run([self.tools/'lean', '-R', self.work, '--run', self.probe, file, lake_path],
                       capture_output=True)
        if probe.returncode:
            raise ValueError(probe.stderr.decode().strip() or 'cannot resolve compiled imports')
        records = probe.stdout.splitlines()
        self.watch(started, map(json.loads, records[1:]), lake_path)
        return int(records[0]), len(records) - 1

    def watch(self, started, records, lake_path=''):
        paths = dependencies(records, self.tools, lake_path)
        if self.guard is None:
            self.guard = Guard(paths)
        else:
            self.guard.extend(paths)
        for path in paths:
            try:
                stat = os.stat(path)
            except FileNotFoundError:
                continue
            if stat.st_ctime_ns >= started and not os.path.isdir(path):
                self.stale = True
                raise Changed('dependency changed during discovery')
        self.verify()

    def declaration(self, action, module, name, client, program, source):
        key = action, module, program
        if self.key and key != self.key:
            self.close()
        if not self.lookup:
            started = time.time_ns()
            self.tmp = tempfile.TemporaryDirectory(dir=self.work)
            self.lookup = interface.start(self.tools/'lean', program, Path(self.tmp.name),
                                          cwd=Path.cwd(), env=os.environ)
            try:
                records = interface.imports(self.lookup)
                self.watch(started, records)
            except Exception:
                self.close()
                raise
            self.key, self.math_id, self.math_count = key, uuid.uuid4().hex, len(records)
        def caller():
            if not client:
                return ()
            relative = client.replace('.', '/')
            return (stamp(Path(source)),
                    stamp(Path('.lake/build/lib/lean')/(relative+'.ilean')))
        before = caller()
        answer = interface.query(self.lookup, module, name, client, source=source)
        if before != caller():
            raise Changed('caller changed during lookup')
        if action == 'stdin':
            return answer
        if answer is None:
            raise ValueError('declaration unavailable in this import')
        return dict(scope='interface', environment_id=self.math_id, imports=self.math_count, module=module,
                    name=name, signature=answer.decode())

    def imports(self, source):
        return sp.check_output([self.tools/'lean', '--stdin', '--deps'],
                               input=source, stderr=sp.PIPE)

    def same_header(self, source, normalized):
        if not normalized.startswith(self.header):
            return False
        # A known command opener at the exact boundary found by Lean cannot
        # extend the imports. On ambiguous edits consult the official driver.
        offset = len(self.header)
        if self.opener and normalized.startswith(self.opener, offset):
            return True
        return (not normalized.startswith((b'module', b'prelude'), offset)
                and self.imports(source) == self.direct)

    def inspect(self, action, arg, source):
        name = arg
        if action in ('goal', 'hover'):
            name, line, column = arg.rsplit(':', 2)
        path = Path(name)
        before = stamp(path)
        if path.read_bytes() != source:
            raise Changed('draft changed before processing')
        digest = hashlib.sha256(source).hexdigest()
        # Parser.mkInputContext counts UTF-8 bytes after CRLF normalization.
        normalized = source.replace(b'\r\n', b'\n')
        if self.mcp and (name != self.file or
                         (digest != self.digest and not self.same_header(source, normalized))):
            self.close()

        def synchronize():
            return beam.tool('lean_sync', path=name, diagnostic_scope='all', diagnostics_in_result=True)

        if self.mcp:
            sync = synchronize()
        else:
            self.direct = self.imports(source)
            # Register the closure while Beam opens the document. Only the
            # first sync overlaps. No reply escapes before both checks finish.
            started = time.time_ns()
            lake_path = sp.check_output([self.tools/'lake', '--no-cache', 'env', 'printenv', 'LEAN_PATH'],
                                        text=True, stderr=sp.PIPE).rstrip('\n')
            self.mcp = beam.mcp = sp.Popen([self.tools/'lean-beam-mcp'], text=True,
                                           encoding='utf-8', stdin=sp.PIPE, stdout=sp.PIPE)
            try:
                beam.initialize()
                with ThreadPoolExecutor(1) as pool:
                    first = pool.submit(synchronize)
                    offset, self.doc_count = self.arm(started, source, lake_path)
                    sync = first.result()
            except Exception:
                self.close()
                raise
            self.header = normalized[:offset]
            token = re.match(rb'/-[!-]|@\[|#|[A-Za-z_]+\s', normalized[offset:])
            self.opener = token[0] if token and token[0].strip() not in (
                b'public', b'meta', b'module', b'prelude', b'import') else None
            self.file, self.doc_id = name, uuid.uuid4().hex
            self.last, self.digest, self.version, self.strict = [], None, 0, None
        ver = sync['version']
        if type(ver) is not int or ver < 1 or ver < self.version or (ver == self.version and digest != self.digest):
            raise Changed('unexpected Beam document version')
        status = beam.diagnostics(sync, name, ver)
        diag = sync['diagnostics']
        items = diag['items']
        if self.version != ver or self.digest != digest or items != self.last:
            self.strict = None
            self.delta = difference(self.last, items)
            self.last = items
        self.digest, self.version = digest, ver
        result = dict(scope='preview', environment_id=self.doc_id, source_id=digest,
                      path=name, version=ver, imports=self.doc_count, status=status, counts=diag['counts'])
        if action == 'verify':
            self.strict = None
            check = sp.run([self.tools/'lean', '-j2', '-DautoImplicit=false', '-DwarningAsError=true',
                            '--stdin', name], input=source, capture_output=True)
            self.strict = check.returncode
            result.update(scope='strict', stdout=check.stdout.decode(), stderr=check.stderr.decode())
        result['strict_exit'] = self.strict
        if action in ('goal','hover'):
            result.update(position.query(beam.tool, action, name, source, ver, int(line), int(column)))
            result.update(line=int(line), column=int(column))
        if action == 'preview':
            result.update(diagnostics=diag, delta=self.delta)
        if action == 'errors':
            errors = [i for i in items if i['severity'] == 'error']
            errors.sort(key=lambda e: (e['range']['start']['line'], e['range']['start']['character']))
            declaration = None
            if errors:
                symbols = beam.tool('lean_document_symbols', path=name, version=ver)
                if symbols['document_progress']['done'] is not True:
                    raise Changed('incomplete symbol response')
                declaration = declaration_at(symbols['value'], errors[0]['range']['start'])
            result.update(first=errors[0] if errors else None, declaration=declaration,
                          additional=max(0, len(errors)-1),
                          delta={k: len(v) for k, v in self.delta.items()})
        if stamp(path) != before or path.read_bytes() != source:
            raise Changed('draft changed while querying')
        return result

    def handle(self, message):
        *fields, data = message.split(b'\0', 9)
        cwd, bin_path, lean_path, src_path, action, arg, module, name, client = (
            part.decode() for part in fields)
        if action == 'stop':
            self.close()
            return b'\0', True
        source = ''
        if action == 'stdin':
            program = interface.program(data, module)
            if program is None or (client and not interface.valid_client(client)):
                return bytes([64]), False
            if client:
                relative = client.replace('.', '/') + '.lean'
                # Older pinned scripts always read callers under test/.
                source = arg if 'LG_CLIENT_FILE' in data.decode() else 'test/' + relative
                path = Path(source)
                if path.is_absolute() or '..' in path.parts or not (
                        source == relative or source.endswith('/' + relative)):
                    return bytes([64]), False
        elif action == 'type':
            module, name, client = arg, data.decode(), ''
            program = interface.native(module)
            if not program:
                raise ValueError('invalid module name')
        if (cwd != os.getcwd() or bin_path != str(self.tools) or
                lean_path != os.environ.get('LEAN_PATH','') or src_path != os.environ.get('LEAN_SRC_PATH','')):
            return bytes([75])+b'megalurbo: different worktree, toolchain or search path\n', False
        self.verify()
        if action in ('type','stdin'):
            try:
                result = self.declaration(action, module, name, client, program, source)
            except (OSError, sp.SubprocessError):
                self.verify()
                self.close()
                if action == 'stdin':
                    return bytes([64]), False
                raise
        else:
            result = self.inspect(action, arg, data)
        self.verify()
        if result is None:
            return bytes([64]), False
        if isinstance(result, bytes):
            return b'\0'+result, False
        code = int(action == 'verify' and result['strict_exit'] != 0)
        return bytes([code])+json.dumps(result, ensure_ascii=False, separators=(',', ':')).encode()+b'\n', False


def main(bin_path, directory, probe):
    state = Path(directory)
    state.mkdir(mode=0o700, exist_ok=True)
    if state.is_symlink() or state.stat().st_mode & 0o077:
        raise ValueError('owner directory must be private')
    pipe = state/'in'
    with (state/'lock').open('a') as owner, tempfile.TemporaryDirectory(dir=state) as work:
        fcntl.flock(owner, fcntl.LOCK_EX | fcntl.LOCK_NB)
        context = Context(Path(bin_path), Path(work), probe)
        pipe.unlink(missing_ok=True)
        os.mkfifo(pipe, 0o600)
        try:
            with os.fdopen(os.open(pipe, os.O_RDWR),'rb') as channel:
                print('ready', flush=True)
                for raw in channel:
                    token = raw.decode().strip()
                    if not token.replace('-', '').isdigit():
                        continue
                    request = state/token
                    if not request.is_file():
                        continue
                    stop = False
                    try:
                        answer, stop = context.handle(request.read_bytes())
                    except Changed as exc:
                        context.close()
                        answer = bytes([75])+f'megalurbo: {exc}\n'.encode()
                    except (ValueError, OSError, EOFError, sp.SubprocessError, KeyError, TypeError) as exc:
                        if not isinstance(exc, ValueError):
                            context.close()
                        answer = bytes([70])+f'megalurbo: {exc}\n'.encode()
                    tmp = Path(work)/'response'
                    tmp.write_bytes(answer)
                    tmp.replace(state/(token+'.out'))
                    if stop:
                        break
        finally:
            pipe.unlink(missing_ok=True)
            context.close()
