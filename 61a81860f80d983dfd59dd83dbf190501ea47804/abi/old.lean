import LeanGeometry.GMT.MeanCurvatureFlow.ChartCurvature
import LeanGeometry.Geometry.Submanifold.Variation
import LeanGeometry.Geometry.Submanifold.Variation.MaterialVariation
import LeanGeometry.Geometry.Submanifold.Variation.VectorTransport
import LeanGeometry.Ilmanen1995.BrakkeTestSlope
import LeanGeometry.Ilmanen1995.IntegralSurfaceVarifold
import LeanGeometry.Ilmanen1995.LowDefectSurfaceSlice
import LeanGeometry.Ilmanen1995.MaterialSecondFundamental
import LeanGeometry.Ilmanen1995.MaterialVarifoldFirstVariation
import LeanGeometry.Ilmanen1995.StaticShrinkerSpatialTangents
import LeanGeometry.Ilmanen1995.StrongTangentOfLowDefect
import LeanGeometry.Ilmanen1995.StrongTangentProjectionPatches
import LeanGeometry.Ilmanen1995.SurfaceVarifold
import LeanGeometry.Ilmanen1995.VectorFirstVariation
import LeanGeometry.Ilmanen1995.WeakVarifoldFirstVariation
import LeanGeometry.MeanCurvatureFlow.Basic
import Lean

/-! Historical audit client. Run the same file against both built checkouts.
It intentionally imports from outside the module system to see private declarations
and definition bodies. No theorem proofs are used as substitutes for types. -/

open Lean Elab Command

namespace IlmanenMigration

private def node (tag : String) (args : List Json) : Json :=
  Json.arr ((toJson tag :: args).toArray)

private partial def level : Level → Json
  | .zero => toJson 0
  | .succ u => node "succ" [level u]
  | .max u v => node "max" [level u, level v]
  | .imax u v => node "imax" [level u, level v]
  | .param n => node "param" [toJson n.toString]
  | .mvar _ => panic! "Unexpected level metavariable"

/-- A DAG local to the dump. Structural equality retains binder annotations.
Metadata has no kernel semantics. Bound occurrences use de Bruijn indices. -/
private partial def emit (out : IO.FS.Handle) (e : Expr) :
    StateT (ExprStructMap Nat) IO Nat := do
  if let some id := (← get)[ExprStructEq.mk e]? then return id
  let arg (t : Expr) := toJson <$> emit out t
  let row ← match e with
    | .bvar i => pure <| node "bvar" [toJson i]
    | .sort u => pure <| node "sort" [level u]
    | .const n us => pure <| node "const" [toJson n.toString, toJson (us.map level)]
    | .app f a => do pure <| node "app" [← arg f, ← arg a]
    | .lam n t b i => do
      pure <| node "lam" [toJson n.toString, toJson (reprStr i), ← arg t, ← arg b]
    | .forallE n t b i => do
      pure <| node "forall" [toJson n.toString, toJson (reprStr i), ← arg t, ← arg b]
    | .letE n t v b nd => do
      pure <| node "let" [toJson n.toString, toJson nd, ← arg t, ← arg v, ← arg b]
    | .lit (.natVal n) => pure <| node "nat" [toJson n]
    | .lit (.strVal v) => pure <| node "str" [toJson v]
    | .proj n i b => do pure <| node "proj" [toJson n.toString, toJson i, ← arg b]
    | .mdata _ t => return ← emit out t
    | .fvar _ | .mvar _ => throw <| IO.userError "Expected a closed declaration"
  let id := (← get).size
  modify (·.insert e id)
  out.putStrLn row.compress
  return id

private def info : ConstantInfo → String × Option Expr × List Name
  | .thmInfo _ => ("theorem", none, [])
  | .defnInfo v => (if v.hints.isAbbrev then "abbrev" else "def", some v.value, [])
  | .opaqueInfo v => ("opaque", some v.value, [])
  | .inductInfo v => ("inductive", none, v.ctors)
  | .ctorInfo _ => ("ctor", none, [])
  | .recInfo _ => ("rec", none, [])
  | .axiomInfo _ => ("axiom", none, [])
  | .quotInfo _ => ("quot", none, [])

run_cmd do
  let some dest ← IO.getEnv "ILMANEN_DUMP" | throwError "Set ILMANEN_DUMP to an output path"
  let out ← IO.FS.Handle.mk dest .write
  let env ← getEnv
  let mut cache : ExprStructMap Nat := {}
  for modName in env.header.moduleNames, data in env.header.moduleData do
    unless (`LeanGeometry).isPrefixOf modName && !(`LeanGeometry.GMT.QValued).isPrefixOf modName do
      continue
    for n in data.constNames do
      let ci ← getConstInfo n
      let line := (← findDeclarationRanges? n).map fun r => r.selectionRange.pos.line
      let (kind, value, ctors) := info ci
      let ((ty, body), next) ← (do
        let ty ← emit out ci.type
        let body ← value.mapM (emit out)
        pure (ty, body)).run cache
      cache := next
      out.putStrLn (node "decl" [toJson n.toString, toJson modName.toString, toJson line,
        toJson (isPrivateName n), toJson kind, toJson (ci.levelParams.map Name.toString),
        toJson ty, toJson body, toJson (ctors.map Name.toString)]).compress
  out.flush

end IlmanenMigration
