import Lean.Environment
import Lean.Util.InstantiateLevelParams
open Lean

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "old object directory required")
  initSearchPath (← findSysroot)
  let save ← searchPathRef.get
  let m := `LeanGeometry.Huisken1990.ClassicalFlow
  let n := `LeanGeometry.Geometry.Submanifold.MaterialCover
  let base := `LeanGeometry.Huisken1990.classicalMaterialCover
  searchPathRef.set (dir :: save)
  let ea ← importModules #[{module := m}] {} (level := .private)
  searchPathRef.set save
  let eb ← importModules #[{module := n}] {} (level := .private)
  let proofs := [1,2,3,4].map (fun k ↦ base.str s!"_proof_{k}")
  let rename (e : Expr) := e.replace fun
    | .const c lvls =>
      let u := privateToUserName c
      if proofs.contains u && c == mkPrivateNameCore n u then
        some (mkConst (mkPrivateNameCore m u) lvls)
      else none
    | _ => none
  for name in proofs ++ [base] do
    let some a := ea.find? (if name == base then name else mkPrivateNameCore m name)
      | throw (IO.userError "missing old proof")
    let some b := eb.find? (if name == base then name else mkPrivateNameCore n name)
      | throw (IO.userError "missing new proof")
    let norm (e : Expr) := rename (e.instantiateLevelParams b.levelParams (a.levelParams.map Level.param))
    let some av := a.value? (allowOpaque := true) | throw (IO.userError "missing original body")
    let some bv := b.value? (allowOpaque := true) | throw (IO.userError "missing current body")
    let sameType := (a.type == norm b.type)
    let sameBody := (av == norm bv)
    IO.println s!"{name}  params {a.levelParams} -> {b.levelParams}  type {sameType}  value {sameBody}"
    unless sameType && sameBody && a.levelParams.length == b.levelParams.length do
      throw (IO.userError "check expression change")
