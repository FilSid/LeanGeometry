"""Resident declaration lookups and exact Megaloogle Interface.lean adaptation.

The enclosing owner serializes requests and guards the immutable import view.
For a scripted caller, fall back to the original --stdin on misses and errors.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import selectors
import subprocess
import time

_INTERFACE = 'ce9745137fd1958303ebdd39f751d1d882491a77ede03c9631b11abff3029aba'
_LEGACY = '6582543669e70038f5a33c754e91b42d18ff7573b873b6e13eb1cda01e086935'

# run_cmd has isolated streams. One small imported module transfers a closure
# over the original command environment to --run, where real stdio is available.
_STATE = '''module
public initialize Megalurbo.Interface.dispatch : IO.Ref (Option (String → IO String)) ← IO.mkRef none
'''.encode()

_LOOP = '''
run_cmd
  let context ← read
  let initial ← get
  Megalurbo.Interface.dispatch.set (some (fun request => do
    let reply := fun value => (Json.arr #[.str request, value]).compress
    if request == "imports\\n" then
      let mut paths := #[]
      for mod in initial.env.header.modules do
        if mod.module == `MegalurboInterfaceState then continue
        let path ← findOLean mod.module
        paths := paths.push (toJson (mod.module.getRoot.toString (escape := false), path.toString))
      return reply (.arr paths)
    let result ← EIO.toIO' <| ((megalurboLookup request).run context).run { initial with messages := {} }
    let .ok (_, state) := result | return reply .null
    let mut text := ""
    for msg in state.messages.toList do
      unless msg.severity == .information do return reply .null
      text := text ++ (← msg.toString)
    return reply (.str text)))

public def main : IO Unit := do
  let some lookup ← Megalurbo.Interface.dispatch.get | throw (IO.userError "missing dispatcher")
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    output.putStrLn (← lookup line)
    output.flush
'''


def _module(value):
    return all(part and all(c.isalnum() or c in "_'" for c in part) for part in value.split('.'))


def header(module: str, *, public=False) -> bytes:
    """Imports to pin for the lifetime of either kind of lookup."""
    if not _module(module):
        raise ValueError('expected a module name')
    return f'module\n{"public " if public else ""}import {module}\nmeta import Lean\n'.encode()


def program(script: bytes, module: str) -> bytes | None:
    """Keep the original parser, options, signature and field printer verbatim."""
    if not _module(module) or not script.startswith(header(module)):
        return None
    body = script.split(b'\n', 2)[2]
    if sha256(body).hexdigest() not in (_INTERFACE, _LEGACY):
        return None
    definitions, command = script[len(header(module)):].decode().split('\nrun_cmd\n')
    logic = command[command.index('  let id := name.toName\n'):]
    return header(module) + _driver(module, definitions, logic)


def native(module: str) -> bytes | None:
    """Inspect a fully qualified name visible from this import, including reexports."""
    if not _module(module):
        return None
    definitions = '''
open Lean Meta Elab
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.piBinderTypes true
set_option pp.funBinderTypes true
set_option pp.maxSteps 1000000
'''
    logic = '''
  unless client.isEmpty do throwError "native queries do not take an example"
  Command.liftTermElabM do
    let env ← getEnv
    let some decl := (env.setExporting true).find? name.toName | throwError "unavailable declaration"
    let sig ← PrettyPrinter.ppSignature decl.name
    logInfo (MessageData.ofFormatWithInfos sig)
    if isStructure env decl.name then
      let fields := getStructureFieldsFlattened env decl.name (includeSubobjectFields := false)
      let head ← mkConstWithLevelParams decl.name
      forallTelescope decl.type fun args _ =>
        withLocalDeclD `self (mkAppN head args) fun obj => do
          for field in fields do
            let ty ← inferType (← mkProjection obj field)
            logInfo m!"  {field} : {ty}"
'''
    # Only this import is public. The lookup must not make declarations from
    # the private helper and `meta import Lean` visible through an unrelated module.
    return header(module, public=True) + _driver(module, definitions, logic)


def _driver(module, definitions, logic):
    return f'''import MegalurboInterfaceState
meta import MegalurboInterfaceState
{definitions}
private meta def megalurboLookup (request : String) : Command.CommandElabM Unit := do
  let .ok (.arr #[.str origin, .str name, .str client, .str src]) := Json.parse request
    | throwError "invalid interface request"
  let _ := src
  unless origin == "{module}" do throwError "wrong interface owner"
{logic}
{_LOOP}'''.encode()


def start(lean, script: bytes, directory: Path, *, cwd, env):
    """Use an empty owner-private directory and retain it until process exit."""
    directory = Path(directory).resolve()
    state = directory/'MegalurboInterfaceState.lean'
    driver = directory/'MegalurboInterface.lean'
    for path, data in ((state, _STATE), (driver, script)):
        with path.open('xb') as out:
            out.write(data)
    paths = [str(directory)]
    if env.get('LEAN_PATH'):
        paths.append(env['LEAN_PATH'])
    env = dict(env, LEAN_PATH=os.pathsep.join(paths))
    args = [lean, '-R', directory]
    try:
        subprocess.run([*args, '-o', state.with_suffix('.olean'), state], cwd=cwd, env=env,
                       capture_output=True, check=True, timeout=30)
    except subprocess.SubprocessError as e:
        raise OSError('Lean interface initialization failed') from e
    return subprocess.Popen([*args, '--run', driver], cwd=cwd, env=env, bufsize=0,
                            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)


def valid_client(client):
    return _module(client)


def _exchange(proc, request, timeout):
    pending = memoryview(request.encode())
    deadline = time.monotonic() + timeout
    buf = bytearray()
    with selectors.DefaultSelector() as events:
        os.set_blocking(proc.stdin.fileno(), False)
        events.register(proc.stdin, selectors.EVENT_WRITE)
        while not buf.endswith(b'\n'):
            left = deadline - time.monotonic()
            if left <= 0 or not events.select(left):
                raise TimeoutError('Lean interface timed out')
            if pending:
                pending = pending[proc.stdin.write(pending) or 0:]
                if not pending:
                    events.unregister(proc.stdin)
                    events.register(proc.stdout, selectors.EVENT_READ)
                continue
            chunk = os.read(proc.stdout.fileno(), 65536)
            if not chunk:
                raise OSError('Lean interface closed')
            buf.extend(chunk)
    try:
        packet = json.loads(buf)
    except ValueError as e:
        raise OSError('unexpected Lean interface output') from e
    if not isinstance(packet, list) or len(packet) != 2 or packet[0] != request:
        raise OSError('misdirected Lean interface reply')
    return packet[1]


def imports(proc):
    """The effective transitive imports, including IR-only modules."""
    result = _exchange(proc, 'imports\n', 120)
    if not isinstance(result, list) or not result:
        raise OSError('missing import list')
    return result


def query(proc, module, name, client, timeout=60, *, source=''):
    """Return stock output bytes or None for fallback. Discard the owner on I/O errors."""
    if not name or (client and not valid_client(client)):
        return None
    request = json.dumps([module, name, client or '', source], ensure_ascii=False) + '\n'
    result = _exchange(proc, request, timeout)
    return result.encode() if isinstance(result, str) and result else None
