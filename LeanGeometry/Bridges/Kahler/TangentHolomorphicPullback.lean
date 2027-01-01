module

public import LeanGeometry.Bridges.Kahler.ComplexFrame
public import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.LinearAlgebra.Determinant.Basic
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-! # Tangential pullbacks at critical points -/

namespace LeanGeometry.Kahler

open Filter
open scoped Topology

variable {m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "V" => (Fin m → ℂ)

/-- A complex differentiable change of parameters multiplies the density of a
pulled-back top form by the absolute real Jacobian, even at critical points. -/
public theorem formPullback_eq_abs_det_smul_of_hasFDerivAt
    (R : Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ) {A : V → V} {A' : V →L[ℂ] V}
    {F G : V → Y} {p : V} (ha : HasFDerivAt A A' p)
    (hF : DifferentiableAt ℝ F (A p)) (he : G =ᶠ[𝓝 p] F ∘ A) :
    (R (G p)) (fun j ↦ fderiv ℝ G p (complexFrame m j)) =
      |(A'.restrictScalars ℝ).det| •
        (R (F (A p))) (fun j ↦ fderiv ℝ F (A p) (complexFrame m j)) := by
  have hn : 0 ≤ (A'.restrictScalars ℝ).det := by
    change 0 ≤ LinearMap.det (A'.toLinearMap.restrictScalars ℝ)
    rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
    exact Complex.normSq_nonneg _
  rw [he.eq_of_nhds, he.fderiv_eq,
    (hF.hasFDerivAt.comp p (ha.restrictScalars ℝ)).fderiv, abs_of_nonneg hn]
  let W := (R (F (A p))).compContinuousLinearMap (fderiv ℝ F (A p))
  exact DFunLike.congr_fun (AlternatingMap.compLinearMap_eq_det_smul (complexFrameBasis m)
    W.toAlternatingMap (A'.restrictScalars ℝ).toLinearMap) (complexFrame m)

end LeanGeometry.Kahler
