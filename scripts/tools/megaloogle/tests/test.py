"""Offline CLI integration check, using only a temporary worktree fixture."""
import contextlib
import json
import os
from pathlib import Path
import shutil
import sqlite3
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BINARY = Path(os.environ.get("MEGALOOGLE_BIN", ROOT/"target/release/megaloogle")).resolve()
TURBO = Path(os.environ["MEGALURBO_BIN"]).resolve() if os.getenv("MEGALURBO_BIN") else None


def run(*args, ok=True):
    p = subprocess.run([BINARY, *args], text=True, capture_output=True,
                       env=dict(os.environ, MEGALOOGLE_DIR=".lake/megaloogle"))
    assert (p.returncode == 0) == ok, (args, p.stderr)
    return p.stdout


def fixture(module, name, deps=(), imports=(), private=(), import_all=()):
    mod = f"Library.{module}"
    Path(f"Library/{module}.lean").write_text(
        f"/-- A curved manifold -/\ntheorem {name} : True := by trivial\n")
    refs = {json.dumps({"c": {"m": mod, "n": target}}):
            {"usages": [[1, 0, 1, 5, name]]} for target in deps}
    Path(f".lake/build/lib/lean/Library/{module}.ilean").write_text(
        json.dumps({"module": mod, "decls": {name: [1, 0, 1, 5, 1]},
                    "references": refs,
                    "directImports": [[f"Library.{i}", i in private, i in import_all, False]
                                      for i in imports]}))


def test():
    for d in ["Library", "test/Examples", ".lake/build/lib/lean/Library"]:
        Path(d).mkdir(parents=True)
    for f in ["Library.lean", "lean-toolchain", "lake-manifest.json"]:
        Path(f).touch()
    fixture("A", "G.seed")
    fixture("B", "G.helper")
    fixture("C", "G.example", ["G.seed", "G.helper"], ["A", "B"])
    fixture("D", "G.goal", ["G.seed", "G.helper"], ["C"])
    fixture("E", "G.future", ["G.seed", "G.goal"], ["D"])
    # Over a hundred short names compete with a fully qualified long hit.
    fixture("Rare", "G.angle")
    Path("Library/Rare.lean").write_text(
        "\ntheorem G.angle " + " ".join(f"(x{i} : Nat)" for i in range(80))
        + " : True := trivial\n"
        + "".join(f"theorem G.angle_{i} : True := trivial\n" for i in range(110)))
    Path(".lake/build/lib/lean/Library/Rare.ilean").touch()
    build = ("build", "--scope", "branch")
    local = ("--scope", "branch")
    run(*build)
    assert "G.seed" in run("find", "curved manifold", *local)
    assert "True" in run("show", "G.helper", *local)
    assert "G.example" in run("uses", "G.seed")
    assert "G.helper" in run("deps", "G.goal")
    contexts = run("suggest", "G.seed", "--at", "Library.D", "--context")
    assert contexts.count("use Library/C.lean:2") == 2
    exact = run("find", "G.angle", *local, "-n", "1")
    assert exact.startswith("G.angle\tLibrary/Rare.lean:2\t")
    assert run("find", "G.angle", *local).startswith(exact)
    assert not run("find", "G.angle", "--kind", "def", *local)
    assert len(run("find", "curved", *local, "-n", "1").splitlines()) == 1
    assert "G.example" in run("similar", "G.goal")
    assert run("suggest", "G.seed", "--at", "Library.D").splitlines() == [
        "G.example\tLibrary/C.lean:2\tshared=G.seed",
        "G.helper\tLibrary/B.lean:2\tvia=G.example"]
    assert not run("suggest", "G.future", "--at", "Library.D")
    assert "used_by=G.example" in run("suggest", "G.example", "--at", "Library.D")
    assert run("suggest", "G.helper", "G.seed", "--at", "Library.D") == run(
        "suggest", "G.seed", "G.helper", "G.seed", "--at", "Library.D")
    # Goal text is read as data. Binder order and pasted Infoview context
    # should not change the result when the referenced symbols are the same.
    at_d = ("--at", "Library.D")
    probe = run("suggest", "G.seed", *at_d, "--goal", "G.seed", "--hyp", "ha : True",
                "--hyp", "hb : True")
    assert probe == run("suggest", *at_d, "--goal", "ha : True\nhb : True\n⊢ G.seed")
    assert probe == run("suggest", *at_d, "--goal", "True " * 256 + "⊢ G.seed")
    assert not run("suggest", *at_d, "--goal", "G.future")
    run("suggest", "--goal", "G.seed", ok=False)
    run("suggest", "G.seed", "--hyp", "h : True", ok=False)
    run("find", "angle", "--goal", "True", ok=False)
    run("find", "angle", "--examples", ok=False)
    run("uses", "G.seed", "--examples", "--at", "../Secret", ok=False)
    run("uses", "G.seed", "--examples", "--scope", "upstream", ok=False)
    assert "| import Library.A" in run("show", "G.seed", *local, "--context")
    assert "| theorem G.example" in contexts
    assert len(run("find", "angle", *local, "--context").splitlines()) == 2
    test = Path("test/Examples/Client.lean")
    test.write_text("import Library.A\nexample : True :=\n  G.seed\nassert_no_sorry G.seed\n")
    il = Path(".lake/build/lib/lean/Examples/Client.ilean")
    il.parent.mkdir(exist_ok=True)
    mod = "Examples.Client"
    key = json.dumps({"c": {"m": "Library.A", "n": "G.seed"}})
    il.write_text(json.dumps({"module": mod, "decls": {}, "directImports": [], "references": {
        key: {"usages": [[2, 2, 2, 8, "_private.Client.0._example"], [3, 16, 3, 22]]}}}))
    examples = ("uses", "G.seed", "--examples")
    expected = "G.seed\ttest/Examples/Client.lean:3\texample | import Library.A | G.seed\n"
    assert run(*examples, "--at", mod) == expected
    assert not run(*examples)
    paired = ("show", "G.seed", "--at", mod)
    summary = run(*paired)
    assert summary.startswith("G.seed\tLibrary/A.lean:2\tlemma : True | import Library.A")
    assert summary.endswith(" | example test/Examples/Client.lean:3 | G.seed\n")
    assert run(*paired, "--context") == summary
    run(*paired, "--scope", "upstream", ok=False)
    run("show", "G.seed", "--at", "../Secret", ok=False)
    run("show", "G.unknown", "--at", mod, ok=False)
    run("show", "G.helper", "--at", mod, ok=False)
    original = il.read_text()
    # A name alone, a different origin and a bare assertion cannot supply this caller.
    il.write_text(original.replace("Library.A", "Library.B"))
    run(*paired, ok=False)
    il.write_text(original.replace("_example", "other"))
    run(*paired, ok=False)
    il.write_text(original)
    run(*build)
    assert run(*examples) == expected
    assert run(*paired) == summary
    compiled = Path(".lake/build/lib/lean/Library/A.ilean")
    compiled.write_text(compiled.read_text() + "\n")
    os.utime(compiled, (il.stat().st_mtime + 1,) * 2)
    run(*paired, ok=False)
    run(*build)
    run(*paired, ok=False)
    os.utime(il, (compiled.stat().st_mtime + 1,) * 2)
    assert run(*paired) == summary
    test.write_text("example : True := trivial\n")
    os.utime(test, (il.stat().st_mtime + 2,) * 2)
    assert not run(*examples)
    run(*examples, "--at", mod, ok=False)
    run(*paired, ok=False)
    test.unlink()
    assert not run(*examples)
    run(*examples, "--at", mod, ok=False)
    il.unlink()
    run(*build)
    run("suggest", "G.seed", "--goal", "--at", "Library.D", ok=False)
    # A private import is visible to the importer but is not re-exported.
    # `import all` grants access through just the uninterrupted prefix.
    fixture("Inside", "G.internal", ["G.seed"], ["A"])
    fixture("Bridge", "G.bridge", ["G.seed", "G.internal"], ["A", "Inside"], private=["Inside"])
    fixture("Public", "G.pub", imports=["Bridge"])
    fixture("Full", "G.full", imports=["Bridge"], private=["Bridge"], import_all=["Bridge"])
    fixture("Dual", "G.dual", imports=["Bridge"])
    il = Path(".lake/build/lib/lean/Library/Dual.ilean")
    data = json.loads(il.read_text())
    data["directImports"].append(["Library.Bridge", True, True, False])
    il.write_text(json.dumps(data))
    fixture("DualChild", "G.child", imports=["Dual"])
    fixture("Stop", "G.stop", imports=["Public"], import_all=["Public"])
    fixture("Chain", "G.chain", imports=["Full"], import_all=["Full"])
    run(*build)
    for client in ["Public", "Stop", "DualChild"]:
        result = run("suggest", "G.seed", "--at", f"Library.{client}", "--context")
        assert "G.bridge" in result and "G.internal" not in result
        assert not run("suggest", "G.internal", "--at", f"Library.{client}")
    for client in ["Bridge", "Full", "Chain", "Dual"]:
        assert "G.internal" in run("suggest", "G.seed", "--at", f"Library.{client}")
    # Contrast two graph-identical candidates with different signatures.
    for i, sym in enumerate(["IsSmooth", "IsClosed"]):
        mod, name = f"Choice{i}", f"G.choice{i}"
        fixture(mod, name, ["G.seed"], ["A"])
        Path(f"Library/{mod}.lean").write_text(
            f"\ntheorem {name} : {sym} G.seed := by trivial\n")
        Path(f".lake/build/lib/lean/Library/{mod}.ilean").touch()
    fixture("Choices", "G.clientChoice", imports=["Choice0", "Choice1"])
    run(*build)
    for i, sym in enumerate(["IsSmooth", "IsClosed"]):
        args = ("suggest", "G.seed", "--at", "Library.Choices", "--goal", f"{sym} G.seed")
        one = run(*args, "-n", "1")
        assert one.startswith(f"G.choice{i}\t") and run(*args, "-n", "5").startswith(one)
    # Names that share only a namespace must not be suggested on that basis.
    fixture("Name", "G.seedStep")
    fixture("Other", "G.unrelated")
    fixture("Client", "G.client", ["G.seedStep"], ["A", "Name", "Other"])
    run(*build)
    lexical = run("suggest", "G.seed", "--at", "Library.Client", "--context")
    assert lexical.startswith("G.seedStep\tLibrary/Name.lean:2\timport=Library.Name")
    assert "G.unrelated" not in lexical and " | use " not in lexical
    run("suggest", "G.seed", "--at", "Missing", ok=False)
    db = Path(".lake/megaloogle/branch.db")
    # Retouching the same source must not change corpus size or BM25 scores.
    def scores():
        conn = sqlite3.connect(f"file:{db}?mode=ro", uri=True)
        try:
            return conn.execute(
                "SELECT rank FROM ft WHERE ft MATCH 'angle' ORDER BY rank").fetchall()
        finally:
            conn.close()

    initial = scores()
    assert initial
    for _ in range(2):
        fixture("B", "G.helper")
        run(*build)
        assert scores() == initial
    before = db.stat().st_mtime_ns
    run(*build)
    assert db.stat().st_mtime_ns == before
    Path("Library/B.lean").write_text("\ntheorem replacement : 1 = 1 := rfl\n")
    stale = run("show", "G.helper", *local)
    assert "STALE" in stale and "1 = 1" not in stale
    # A failed refresh must leave the old index usable. An open reader sees
    # the previous snapshot even after another process publishes an update.
    Path("Library/C.lean").unlink()
    fixture("Bad", "G.broken")
    Path(".lake/build/lib/lean/Library/Bad.ilean").write_text("{")
    run(*build, ok=False)
    assert "G.example" in run("uses", "G.seed")
    Path("Library/Bad.lean").unlink()
    with sqlite3.connect(f"file:{db}?mode=ro", uri=True) as reader:
        reader.execute("BEGIN")
        count = "SELECT count(*) FROM file WHERE mod='Library.C'"
        assert reader.execute(count).fetchone() == (1,)
        run(*build)
        assert reader.execute(count).fetchone() == (1,)
    reader.close()
    assert not run("show", "G.helper", *local)
    assert "G.example" not in run("uses", "G.seed")
    assert "replacement" in run("find", "replacement", *local)
    fixture("E", "G.next", ["G.seed", "G.fresh"], ["D"])
    run(*build)
    assert "G.next" in run("uses", "G.fresh")
    assert "G.future" not in run("uses", "G.seed")
    with sqlite3.connect(f"file:{db}?mode=ro", uri=True) as reader:
        assert dict(reader.execute("SELECT id,df FROM freq")) == dict(
            reader.execute("SELECT dst,count(*) FROM edge GROUP BY dst"))
    reader.close()
    Path("lean-toolchain").write_text("other")
    run("find", "replacement", *local, ok=False)
    run("build", "--scope", "upstream", ok=False)
    run(*build)
    assert "replacement" in run("find", "replacement", *local)
    assert "G.next" in run("uses", "G.fresh")


def test_layout():
    Path("lean-toolchain").write_text("fixture")
    Path("Demo.lean").write_text("theorem firstResult : True := trivial")
    Path("lakefile.lean").write_text("theorem hiddenConfig : True := trivial")
    dep = Path(".lake/packages/mathlib/Mathlib")
    dep.mkdir(parents=True)
    (dep/"Facts.lean").write_text("theorem otherResult : True := trivial")
    run("build")
    assert "Demo.lean" in run("find", "firstResult")
    assert "Mathlib/Facts.lean" in run("find", "otherResult", "--scope", "upstream")
    assert not run("show", "hiddenConfig")
    Path("tests").mkdir()
    Path("tests/Proof.lean").write_text("theorem helperForTest : True := trivial")
    run("build")
    assert not run("find", "helperForTest", "--scope", "branch")
    Path("src").mkdir()
    Path("Demo.lean").rename("src/Proof.lean")
    config = Path("megaloogle.roots")
    config.write_text("branch src Proof\nupstream .lake/packages/mathlib Mathlib\n")
    run("find", "firstResult", ok=False)
    run("build")
    assert "import Proof" in run("show", "firstResult", "--context")
    config.write_text("branch ../outside Demo")
    run("build", ok=False)


def test_turbo(call, expected, fields):
    env = dict(os.environ, MEGALURBO_HOME=str(Path.cwd()/"state"),
               MEGALOOGLE_LEAN=str(TURBO), MEGALURBO_TIMING="1")
    marker = "megalurbo interface=owner"

    def compare(args, output, resident=True):
        proc = subprocess.run([BINARY, *args], env=env, text=True, capture_output=True,
                              check=True, timeout=120)
        assert proc.stdout == output, proc.stdout
        assert (marker in proc.stderr) == resident, proc.stderr

    compare(call, expected, False)
    with subprocess.Popen([TURBO, "serve"], env=env, stdout=subprocess.PIPE) as owner:
        try:
            assert owner.stdout.readline().strip() == b"ready"
            compare(call, expected)
            compare(["show", "G.Slice", "--full"], fields)
            compare(call, expected)
            subprocess.run([TURBO, "stop"], env=env, check=True, timeout=30)
            assert owner.wait(timeout=30) == 0
        finally:
            if owner.poll() is None:
                owner.terminate()


def test_interface():
    """Use real module artifacts, including syntax that is local to the test."""
    Path("megaloogle.roots").write_text("branch src Library\nbranch checks Examples\n")
    build = Path(".lake/build/lib/lean").resolve()
    lean = shutil.which("lean")
    assert lean
    os.environ.update(LEAN_PATH=str(build), MEGALOOGLE_LEAN=lean)

    def compile_module(root, module, text):
        base = Path(module.replace(".", "/"))
        file = Path(root) / base.with_suffix(".lean")
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(text)
        obj = build / base.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run([lean, "-DwarningAsError=true", "-DautoImplicit=false", "-R", root,
                        "-o", obj, "-i", obj.with_suffix(".ilean"), file], check=True)
        return obj

    obj = compile_module("src", "Library.Probe", """module
namespace G
universe u
variable {α : Type u} [Inhabited α]

public structure Slice (P : α → Prop) : Prop where
  marked : P default
  entire : ∀ x, P x

public theorem take {P : α → Prop} (h : Slice P) (x : α) :
    let y := x
    P y := h.entire x

public abbrev Appears (n : Nat) := n = n
end G
""")
    client = "Examples.Probe"
    test_obj = compile_module("checks", client, """module
import Library.Probe
local notation "V(" n ")" => Fin n
example : G.Appears 0 := rfl
example {P : V(2) → Prop} (h : G.Slice P) (x : V(2)) : P x := by
  have «h𝑥» := G.take h
    x
  exact «h𝑥»
example : G.Appears 1 := by rfl
""")
    run("build", "--scope", "branch")
    at = ("--at", client)
    call = ("show", "G.take", "--full", *at)
    fields = run("show", "G.Slice", "--full")
    for expected in ["G.Slice.{u}", "{α : Type u}", "[Inhabited α]", "marked :", "entire :"]:
        assert expected in fields, fields
    reply = run(*call)
    assert "example RHS checks/Examples/Probe.lean:6" in reply, reply
    assert "have «h𝑥» := G.take h\n    x" in reply and "exact «h𝑥»" not in reply, reply
    assert "P y" in reply and "h.entire" not in reply, reply
    if TURBO:
        test_turbo(call, reply, fields)
    # A resolved reference in a binder or conclusion cannot serve as a proof use.
    for name in ("G.Slice", "G.Appears"):
        assert "example " in run("show", name, *at)
        run("show", name, "--full", *at, ok=False)
    run(*call, "--scope", "upstream", ok=False)
    run(*call, "--context", ok=False)
    run("find", "take", "--full", ok=False)
    run("show", "G.take", "--full", "--at", "../Other", ok=False)
    # Reject a client that predates the source or points to another origin.
    refs = test_obj.with_suffix(".ilean")
    original = refs.read_text()
    os.utime(refs, (0, 0))
    run(*call, ok=False)
    refs.write_text(original.replace("Library.Probe", "Library.Other"))
    run(*call, ok=False)
    refs.write_text(original)
    # The type must belong to this build, not an object outside the indexed pair.
    older = Path("src/Library/Probe.lean").stat().st_mtime - 5
    os.utime(obj, (older, older))
    run(*call, ok=False)
    obj.unlink()
    run(*call, ok=False)


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run without -O so the assertions are active.")
    for key in ("LEAN_PATH", "MEGALOOGLE_LEAN", "LEAN_GEOMETRY_LEAN"):
        os.environ.pop(key, None)
    for check in (test, test_layout):
        with tempfile.TemporaryDirectory() as folder, contextlib.chdir(folder):
            check()
    if "--lean" in sys.argv:
        pins = {name: (ROOT/"examples"/name).read_text()
                for name in ("lake-manifest.json", "lean-toolchain", "lakefile.toml")}
        with tempfile.TemporaryDirectory() as folder, contextlib.chdir(folder):
            for name, text in pins.items():
                Path(name).write_text(text)
            os.environ["MEGALOOGLE_LEAN"] = shutil.which("lean") or "lean"
            assert run("match", "Init", "(?a : Nat) + ?b = ?b + ?a",
                       "Nat.add_assoc", "Nat.add_comm", "Nat.add_zero") == "Nat.add_comm\n"
            assert run("match", "Init", "_ ↔ _", "Iff.symm", "Nat.add_comm") == "Iff.symm\n"
            test_interface()
    print("megaloogle integration checks passed")
