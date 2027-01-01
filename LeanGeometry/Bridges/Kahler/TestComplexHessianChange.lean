module

public import LeanGeometry.Bridges.Kahler.TestComplexHessianPullback
import LeanGeometry.Bridges.Kahler.ComplexTopForm
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Change of coordinates for weighted complex Hessians of test forms -/

public section
namespace LeanGeometry.Kahler

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions Topology

variable {n k : ℕ} {U V : Opens (Fin n → ℂ)}
local notation "E" => (Fin n → ℂ)
variable {θ : 𝓓(U, (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)}
    {η : 𝓓(V, (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)}
    {A : (Fin n → ℂ) → Fin n → ℂ} {f g : (Fin n → ℂ) → ℝ}

/-- The weighted top form transforms by the absolute real Jacobian on
every tuple of vectors. The weights need only agree at the given point. -/
theorem smul_testDDC_pullback {x : E} (hk : k + 2 = n + n) (hA : ContDiffAt ℂ 2 A x)
    (hi : (fderiv ℂ A x).IsInvertible)
    (he : ∀ᶠ y in 𝓝 x, θ y = (η (A y)).compContinuousLinearMap (fderiv ℝ A y))
    (hf : f x = g (A x)) (v : Fin (k + 2) → E) :
    f x • testDDC U k θ x v =
      |(fderiv ℝ A x).det| • (g (A x) • testDDC V k η (A x) v) := by
  obtain ⟨L, hL⟩ := hi
  rw [hf, testDDC_pullback hA he, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    (hA.differentiableAt two_ne_zero).fderiv_restrictScalars ℝ, ← hL, smul_comm _ (g (A x))]
  exact congrArg (g (A x) • ·) (topForm_comp_complexLinearEquiv hk (testDDC V k η (A x)) L v)

section ChangeOfVariables

variable {S : Set (Fin n → ℂ)} (hk : k + 2 = n + n) (hs : MeasurableSet S) (hinj : InjOn A S)
    (hA : ∀ x ∈ S, ContDiffAt ℂ 2 A x) (hi : ∀ x ∈ S, (fderiv ℂ A x).IsInvertible)
    (he : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, θ y = (η (A y)).compContinuousLinearMap (fderiv ℝ A y))
    (hf : ∀ x ∈ S, f x = g (A x))

include hk hs hinj hA hi he hf

/-- Integrability of a weighted pairing is preserved on a single sheet. -/
theorem integrableOn_smul_testDDC_pullback_iff (v : Fin (k + 2) → E) :
    IntegrableOn (fun x ↦ f x • testDDC U k θ x v) S ↔
      IntegrableOn (fun y ↦ g y • testDDC V k η y v) (A '' S) := by
  have hd : ∀ x ∈ S, HasFDerivWithinAt A (fderiv ℝ A x) S x :=
    fun x hx ↦ ((hA x hx).restrict_scalars ℝ).differentiableAt two_ne_zero
      |>.hasFDerivAt.hasFDerivWithinAt
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hd hinj]
  exact integrableOn_congr_fun (fun x hx ↦
    smul_testDDC_pullback hk (hA x hx) (hi x hx) (he x hx) (hf x hx) v) hs

/-- The integral over a measurable sheet equals that over its image when
the test forms agree locally under pullback and the weights agree on the sheet. -/
theorem setIntegral_smul_testDDC_pullback (v : Fin (k + 2) → E) :
    (∫ x in S, f x • testDDC U k θ x v) =
      ∫ y in A '' S, g y • testDDC V k η y v := by
  have hd : ∀ x ∈ S, HasFDerivWithinAt A (fderiv ℝ A x) S x :=
    fun x hx ↦ ((hA x hx).restrict_scalars ℝ).differentiableAt two_ne_zero
      |>.hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs hd hinj]
  exact setIntegral_congr_fun hs (fun x hx ↦
    smul_testDDC_pullback hk (hA x hx) (hi x hx) (he x hx) (hf x hx) v)

end ChangeOfVariables

end LeanGeometry.Kahler
