module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! # Restricting pullbacks to a linear subspace -/

namespace LeanGeometry.Kahler

open Filter
open scoped Topology

/-- Agreement with the composite near the point determines the pulled-back form
on every tuple of vectors in the parameter space. -/
public theorem formPullback_eq_of_comp_eventuallyEq {V E Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ}
    (R : Y → Y [⋀^Fin k]→L[ℝ] ℂ) (L : V →L[ℝ] E) {F : E → Y} {G : V → Y} {p : V}
    (hF : DifferentiableAt ℝ F (L p)) (he : G =ᶠ[𝓝 p] F ∘ L) (v : Fin k → V) :
    (R (G p)) (fun i ↦ fderiv ℝ G p (v i)) =
      ((R (F (L p))).compContinuousLinearMap (fderiv ℝ F (L p))) (fun i ↦ L (v i)) := by
  rw [he.eq_of_nhds, he.fderiv_eq, (hF.hasFDerivAt.comp_continuousLinearMap L p).fderiv]
  rfl

end LeanGeometry.Kahler
