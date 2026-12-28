module

public import LeanGeometry.Geometry.Kahler.Hamilton
import LeanGeometry.Geometry.Kahler.HamiltonLocal
import LeanGeometry.Geometry.Kahler.GradientCartan
import Mathlib.Tactic.Linarith

/-! # Differential of the scalar curvature on a shrinker

The scalar is the complex trace. The correction in the Hamilton identity
removes the additive normalization of the potential, and the rotated
identity identifies its full differential with a Ricci contraction.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)

/-- In the complex trace convention dS(v) = Ric(∇f,v), at every scale. -/
theorem IsKahlerRicciShrinker.scalar_differential (hs : IsKahlerRicciShrinker w f a)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    let S := hs.positive.scalar ∘ e.val.symm
    ContDiffAt ℝ ∞ S z ∧ ∀ v : V,
      fderiv ℝ S z v = hs.positive.ricci.val e z ![hs.positive.chartGradient f e z, Complex.I • v] := by
  intro S
  let F := f ∘ e.val.symm
  let A := hs.positive.chartGradient f e
  obtain ⟨C,hC⟩ := hs.positive.hamilton_identity hs.equation hs.holomorphic
  have hF : ContDiffAt ℝ ∞ F z := smooth_in_chart f e hz
  have hA : ContDiffAt ℝ ∞ A z := hs.positive.chartGradient_smooth f e hz
  have hS : ContDiffAt ℝ ∞ S z := by
    have h := (hF.fderiv_right (m := ∞) (by simp)).clm_apply hA
    refine (((contDiffAt_const (c := C) |>.sub h).add
      ((contDiffAt_const (c := 2 * a)).mul hF)).div_const 2).congr_of_eventuallyEq ?_
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    have he := hC (e.val.symm y)
    rw [hs.positive.gradientSq_apply f e hy, hs.positive.chartGradient_pairing f e hy] at he
    change S y = (C - fderiv ℝ F y (A y) + 2 * a * F y) / 2
    change fderiv ℝ F y (A y) + 2 * S y - 2 * a * F y = C at he
    linarith only [he]
  refine ⟨hS,?_⟩
  let q := a • F - S
  have hf := hF.differentiableAt (by simp)
  have hs' := hS.differentiableAt (by simp)
  have hq : DifferentiableAt ℝ q z := (hf.const_smul a).sub hs'
  have hi : ∀ᶠ y in 𝓝 z, fderiv ℝ F y (Complex.I • A y) = 2 * (0 : ℂ).im := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    simpa only [Complex.zero_im,mul_zero] using hs.positive.chartGradient_rotated_zero f e hy
  have h := (hasFDerivAt_zero_iff_of_rotated_identity (p := F) (q := q)
    (J := fun _ ↦ (0 : ℂ)) (hF.of_le (by simp)) hq
    ((hs.holomorphic e z hz).differentiableAt (by simp)) (differentiableAt_const _) hi).mp
  have he : ∀ v, localDDC F z ![A z,Complex.I • v] = fderiv ℝ q z v := by
    apply h
    apply (hasFDerivAt_const C z (𝕜 := ℝ)).congr_of_eventuallyEq
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    have he := hC (e.val.symm y)
    rw [hs.positive.gradientSq_apply f e hy, hs.positive.chartGradient_pairing f e hy] at he
    change fderiv ℝ F y (A y) + 2 * S y - 2 * a * F y = C at he
    change fderiv ℝ F y (A y) + 2 * (0 : ℂ).re - 2 * (a * F y - S y) = C
    rw [Complex.zero_re]
    linarith only [he]
  intro v
  have hform := congrArg (fun b : ↥(closedForms n X) ↦ b.val e z ![A z,Complex.I • v]) hs.equation
  change hs.positive.ricci.val e z ![A z,Complex.I • v] +
    (ddC n X f).val e z ![A z,Complex.I • v] = a * w.val e z ![A z,Complex.I • v] at hform
  rw [ddC_apply f e hz,hs.positive.chartGradient_pairing f e hz] at hform
  have hdd := he v
  rw [show q = a • F - S from rfl,fderiv_sub (hf.const_smul a) hs',fderiv_const_smul_field] at hdd
  change localDDC F z ![A z,Complex.I • v] = a * fderiv ℝ F z v - fderiv ℝ S z v at hdd
  change hs.positive.ricci.val e z ![A z,Complex.I • v] +
    localDDC F z ![A z,Complex.I • v] = a * fderiv ℝ F z v at hform
  change fderiv ℝ S z v = hs.positive.ricci.val e z ![A z,Complex.I • v]
  linarith only [hform,hdd]

end LeanGeometry.Kahler
