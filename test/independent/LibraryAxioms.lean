import Lean.Environment
import Lean.Util.FoldConsts

/-!
After `lake build --wfail`, run from the repository root:

    lake env lean -DwarningAsError=true --run test/independent/LibraryAxioms.lean

Discover the main library from its sources, including modules with no public import
path from LeanGeometry. Only follow external declarations used by the library.
-/

open Lean

private def libraryModules : IO NameSet := do
  let root : System.FilePath := "LeanGeometry.lean"
  unless ← root.pathExists do
    throw (IO.userError "Expected LeanGeometry.lean in the working directory")
  let mut modules : NameSet := {}
  for path in ← System.FilePath.walkDir "LeanGeometry" do
    unless path.extension == some "lean" do continue
    let mod := (path.withExtension "").components.foldl Name.str .anonymous
    modules := modules.insert mod
  if modules.isEmpty then throw (IO.userError "No LeanGeometry sources found")
  return modules.insert `LeanGeometry

-- The default invocation always discovers the whole library. The additional
-- invocation receives the verified support list from scripts/check_external.py.
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let expected ← match args with
    | [] => libraryModules
    | "--external" :: names => do
      let modules := names.foldl (fun (s : NameSet) n => s.insert n.toName) {}
      unless !modules.isEmpty && modules.toArray.size == names.length do
        throw (IO.userError "Expected a nonempty list of distinct external modules")
      pure modules
    | _ => throw (IO.userError "Unexpected audit arguments")
  let imports := expected.toArray.map fun name => ({ module := name } : Import)
  let env ← importModules imports {} (level := .private)
  let kernel := env.toKernelEnv
  let mut seen : Std.HashSet Name := {}
  let mut axioms : NameSet := {}
  let mut total := 0
  let mut priv := 0
  for mod in expected do
    let some idx := env.getModuleIdx? mod
      | throw (IO.userError s!"Missing module {mod}")
    let some data := env.header.moduleData[idx.toNat]?
      | throw (IO.userError s!"Missing declaration data for {mod}")
    unless data.constNames.size == data.constants.size do
      throw (IO.userError s!"Incomplete declaration data for {mod}")
    if !args.isEmpty then IO.println s!"Module {mod} ({data.constants.size} declarations)"
    for decl in data.constants do
      if !args.isEmpty then IO.println s!"  {decl.name}"
      total := total + 1
      if isPrivateName decl.name then priv := priv + 1
      -- Inspect each local body, even when two modules generate the same name.
      -- Share dependency traversal across all roots to avoid repeated walks of Mathlib.
      let mut pending := #[decl]
      while !pending.isEmpty do
        let ci := pending.back!
        pending := pending.pop
        if ci.isAxiom then
          unless [``propext, ``Classical.choice, ``Quot.sound].contains ci.name do
            throw (IO.userError s!"Unexpected axiom {ci.name} in {decl.name} ({mod})")
          axioms := axioms.insert ci.name
        for name in ci.getUsedConstantsAsSet do
          if seen.contains name then continue
          seen := seen.insert name
          let some dep := kernel.find? name
            | throw (IO.userError s!"Unresolved dependency {name} in {decl.name} ({mod})")
          pending := pending.push dep
  if total == 0 then throw (IO.userError "No declarations found in audited modules")
  IO.println s!"Checked {total} declarations ({priv} private) in {imports.size} modules. \
    Axioms {axioms.toList}"
