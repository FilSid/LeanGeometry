import Lean.DeclarationRange
import Lean.Util.FoldConsts

/-! Inspect the compiled statement and proof separately, including private references.
Public visibility through the selected import is checked by the separate client. -/

open Lean

def main (args : List String) : IO Unit := do
  let mod :: targets := args | throw (IO.userError "Missing module")
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := mod.toName}] {} (level := .private)
  for target in targets do
    let some info := env.toKernelEnv.find? target.toName
      | throw (IO.userError s!"Unknown declaration: {target}")
    let .thmInfo thm := info | throw (IO.userError s!"Expected a theorem: {target}")
    let names (expr : Expr) := toJson <| (expr.getUsedConstants.map Name.toString).qsort (· < ·)
    let some idx := env.getModuleIdxFor? info.name | throw (IO.userError s!"No module for {target}")
    let loc := (declRangeExt.find? (level := .server) env info.name).map fun r =>
      #[r.range.pos.line, r.range.endPos.line]
    IO.println <| (Json.mkObj [
      ("name", toJson target), ("module", toJson env.header.moduleNames[idx.toNat]!.toString),
      ("lines", toJson loc), ("statement", names thm.type), ("proof", names thm.value)]).compress
