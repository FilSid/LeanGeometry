import Lean.Environment
import Lean.Util.FoldConsts

/-!
After building the replacement modules, run this command from the repository root.

    lake env lean -DwarningAsError=true --run scripts/RetirementAudit.lean MODULE ...

Use the same kernel traversal as test/independent/LibraryAxioms.lean, starting
from every declaration in each explicitly requested module, in argument order.
-/

open Lean

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "Expected at least one replacement module")
  let mut expected : NameSet := {}
  let mut imports : Array Import := #[]
  for arg in args do
    if (arg.splitOn ".").any String.isEmpty then
      throw (IO.userError "Empty module name or component")
    let mod := arg.toName
    if expected.contains mod then throw (IO.userError s!"Duplicate module {mod}")
    expected := expected.insert mod
    imports := imports.push { module := mod }
  initSearchPath (← findSysroot)
  let env ← importModules imports {} (level := .private)
  let kernel := env.toKernelEnv
  let mut seen : Std.HashSet Name := {}
  let mut axioms : NameSet := {}
  let mut total := 0
  let mut priv := 0
  for item in imports do
    let mod := item.module
    let some idx := env.getModuleIdx? mod
      | throw (IO.userError s!"Missing module {mod}")
    let some data := env.header.moduleData[idx.toNat]?
      | throw (IO.userError s!"Missing declaration data for {mod}")
    unless data.constNames.size == data.constants.size do
      throw (IO.userError s!"Incomplete declaration data for {mod}")
    if data.constants.isEmpty then throw (IO.userError s!"No declarations in {mod}")
    IO.println s!"Module {mod} ({data.constants.size} declarations)"
    for decl in data.constants do
      IO.println s!"  {decl.name}"
      total := total + 1
      if isPrivateName decl.name then priv := priv + 1
      -- Inspect every local body, including generated names shared by modules.
      -- Only the dependency walks share a visited set.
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
  IO.println s!"Checked {total} declarations ({priv} private) in {imports.size} modules. \
    Axioms {axioms.toList}"
