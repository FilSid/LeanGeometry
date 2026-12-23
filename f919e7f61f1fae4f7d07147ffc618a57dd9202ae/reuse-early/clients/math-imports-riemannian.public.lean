module
public import LeanGeometry.Imports.Riemannian

set_option warningAsError true
open scoped Manifold Bundle

#check @_root_.norm_tangentSpace_vectorSpace
#print axioms norm_tangentSpace_vectorSpace

run_cmd do
  let env := (← Lean.getEnv).setExporting true
  let decl := ``norm_tangentSpace_vectorSpace
  unless (env.find? decl).isSome do throwError "not public {decl}"
  let some idx := env.getModuleIdxFor? decl | throwError "provider missing for {decl}"
  let actual := env.header.moduleNames[idx.toNat]!
  unless actual == `Mathlib.Geometry.Manifold.Riemannian.Basic do
    throwError "unexpected provider {actual} for {decl}"
  Lean.logInfo m!"{decl} from {actual}"

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {x : F} (v : TangentSpace 𝓘(ℝ, F) x)
example : ‖v‖ = ‖NormedSpace.fromTangentSpace x v‖ :=
  norm_tangentSpace_vectorSpace (x := x) (v := v)

example (r : ℝ) : ‖v‖ < r ↔ ‖NormedSpace.fromTangentSpace x v‖ < r := by
  rw [norm_tangentSpace_vectorSpace]

example (w : F) : ‖(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w‖ = ‖w‖ := by
  rw [norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply]
