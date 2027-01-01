module

public import LeanGeometry.Bridges.Kahler.TestComplexHessianChange
import LeanGeometry.Bridges.Kahler.ComplexTopForm
import LeanGeometry.Bridges.Kahler.FiniteLinearIntegral

/-! # Change of coordinates for the wedge of a real two-form with a test form

The two factors need only agree under pullback on the measurable sheet.
The complex orientation gives the absolute value of the real Jacobian.
-/

namespace LeanGeometry.Kahler

open MeasureTheory Set
open ContinuousAlternatingMap (pairedWedge pairedWedge_compContinuousLinearMap)

variable {n k : ℕ}
local notation "E" => (Fin n → ℂ)
local notation "μ₀" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)

variable {W W' : (Fin n → ℂ) → (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    {θ η : (Fin n → ℂ) → (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ}
    {A : (Fin n → ℂ) → Fin n → ℂ}

public section

/-- The top-degree wedge transforms by the absolute real Jacobian on every tuple. -/
theorem pairedWedge_pullback {x : E} (hk : 2 + k = n + n) (hA : ContDiffAt ℂ 2 A x)
    (hi : (fderiv ℂ A x).IsInvertible)
    (hW : W x = (W' (A x)).compContinuousLinearMap (fderiv ℝ A x))
    (hθ : θ x = (η (A x)).compContinuousLinearMap (fderiv ℝ A x))
    (v : Fin (2 + k) → E) :
    pairedWedge μ₀ (μ₀).continuous₂ (W x) (θ x) v =
      |(fderiv ℝ A x).det| • pairedWedge μ₀ (μ₀).continuous₂ (W' (A x)) (η (A x)) v := by
  obtain ⟨L, hL⟩ := hi
  rw [hW, hθ, ← pairedWedge_compContinuousLinearMap,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    (hA.differentiableAt two_ne_zero).fderiv_restrictScalars ℝ, ← hL]
  exact topForm_comp_complexLinearEquiv hk
    (pairedWedge μ₀ (μ₀).continuous₂ (W' (A x)) (η (A x))) L v

variable {S : Set (Fin n → ℂ)} (hk : 2 + k = n + n) (hs : MeasurableSet S) (hinj : InjOn A S)
    (hA : ∀ x ∈ S, ContDiffAt ℂ 2 A x) (hi : ∀ x ∈ S, (fderiv ℂ A x).IsInvertible)
    (hW : ∀ x ∈ S, W x = (W' (A x)).compContinuousLinearMap (fderiv ℝ A x))
    (hθ : ∀ x ∈ S, θ x = (η (A x)).compContinuousLinearMap (fderiv ℝ A x))

include hk hs hinj hA hi hW hθ

/-- Integrability of the wedge is preserved on an injective sheet. -/
theorem integrableOn_pairedWedge_pullback_iff (v : Fin (2 + k) → E) :
    IntegrableOn (fun x ↦ pairedWedge μ₀ (μ₀).continuous₂ (W x) (θ x) v) S ↔
    IntegrableOn (fun y ↦ pairedWedge μ₀ (μ₀).continuous₂ (W' y) (η y) v) (A '' S) := by
  have hd : ∀ x ∈ S, HasFDerivWithinAt A (fderiv ℝ A x) S x :=
    fun x hx ↦ ((hA x hx).restrict_scalars ℝ).differentiableAt two_ne_zero
      |>.hasFDerivAt.hasFDerivWithinAt
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hd hinj]
  exact integrableOn_congr_fun (fun x hx ↦
    pairedWedge_pullback hk (hA x hx) (hi x hx) (hW x hx) (hθ x hx) v) hs

/-- The integrals of the two wedges agree on the sheet and its image. -/
theorem setIntegral_pairedWedge_pullback (v : Fin (2 + k) → E) :
    (∫ x in S, pairedWedge μ₀ (μ₀).continuous₂ (W x) (θ x) v) =
      ∫ y in A '' S, pairedWedge μ₀ (μ₀).continuous₂ (W' y) (η y) v := by
  have hd : ∀ x ∈ S, HasFDerivAt A (fderiv ℝ A x) x :=
    fun x hx ↦ (((hA x hx).restrict_scalars ℝ).differentiableAt two_ne_zero).hasFDerivAt
  symm
  exact setIntegral_image_eq_of_abs_det_smul hs hd hinj
    (fun x hx ↦ pairedWedge_pullback hk (hA x hx) (hi x hx) (hW x hx) (hθ x hx) v)

end

end LeanGeometry.Kahler
