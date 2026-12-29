module

public import LeanGeometry.Bridges.Kahler.DirectImageVariation
import LeanGeometry.Geometry.Kahler.FirstChern
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

/-! # Logarithmic curvature and the variance of the complex score

Renormalize a family by its own mass and apply the two variations to
this family of constant mass. This computes the curvature before any
inequality is used. Both sides are in the original reference measure.
-/

public section
namespace LeanGeometry.Kahler.IsSmoothFamilyOn

open KAWA Complex Set MeasureTheory Filter Function
open scoped ContDiff Topology

variable {d : ℕ} {A X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace X] [ChartedSpace A X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {U : Set (Fin d → ℂ)} {y : Fin d → ℂ}
    {f : (Fin d → ℂ) → X → ℝ} (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ]
local notation "V" => (Fin d → ℂ)

/-- The complex Hessian of the logarithm of the mass is the integral
of the log-density Hessian plus the variance, after division by mass.
At the evaluation point the density relative to μ is one. -/
theorem localDDC_log_integral_exp (hf : IsSmoothFamilyOn A f U) (hU : IsOpen U)
    (hy : y ∈ U) (hzero : ∀ x, f y x = 0) (v : V) :
    let m := fun t ↦ ∫ x, Real.exp (f t x) ∂μ
    let S := fun x ↦ holomorphicPart (fderiv ℝ (fun t ↦ f t x) y) v
    (∫ x, ‖S x - (∫ z, S z ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) =
      (∫ x, -(localDDC (fun t ↦ f t x) y ![v,I • v]) / 2 ∂μ) +
        μ.real univ * (localDDC (Real.log ∘ m) y ![v,I • v] / 2) := by
  intro m S
  let L := Real.log ∘ m
  let g := fun t x ↦ L y + (f t x - L t)
  have hp (t : V) (ht : t ∈ U) : 0 < m t :=
    integral_exp_pos (((hf.continuous ht).rexp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hρ : IsSmoothFamilyOn A (fun t x ↦ Real.exp (f t x)) U :=
    fun t ht e z hz ↦ (hf t ht e z hz).exp
  have hL (t : V) (ht : t ∈ U) : ContDiffAt ℝ ∞ L t :=
    ((hρ.contDiffOn_integral μ hU).contDiffAt (hU.mem_nhds ht)).log (hp t ht).ne'
  have hg : IsSmoothFamilyOn A g U := by
    intro t ht e z hz
    exact contDiffAt_const.add ((hf t ht e z hz).sub ((hL t ht).comp (t,z)
      (f := Prod.fst) contDiffAt_fst))
  have he : (fun t ↦ ∫ x, Real.exp (g t x) ∂μ) =ᶠ[𝓝 y] fun _ ↦ m y := by
    filter_upwards [hU.eventually_mem hy] with t ht
    have hs (x : X) : Real.exp (g t x) = m y / m t * Real.exp (f t x) := by
      rw [show g t x = L y - L t + f t x by dsimp only [g]; ring, Real.exp_add,
        Real.exp_sub, show L y = Real.log (m y) from rfl, show L t = Real.log (m t) from rfl,
        Real.exp_log (hp t ht), Real.exp_log (hp y hy)]
    simp_rw [hs]
    rw [integral_const_mul]
    exact div_mul_cancel₀ _ (hp t ht).ne'
  obtain ⟨hmean,hvar⟩ := hg.variation_of_integral_exp_eq_const μ hU hy
    (fun x ↦ by simp only [g, hzero, zero_sub, add_neg_cancel]) he v
  let a := holomorphicPart (fderiv ℝ L y) v
  have hS (x : X) : holomorphicPart (fderiv ℝ (fun t ↦ g t x) y) v = S x - a := by
    dsimp only [g, S, a]
    rw [fderiv_const_add, fderiv_fun_sub ((hf.contDiffAt hy x).differentiableAt (by simp))
      ((hL y hy).differentiableAt (by simp)), ← holomorphicPartAt_apply, map_sub,
      holomorphicPartAt_apply, holomorphicPartAt_apply]
  have hSi : Integrable S μ := by
    have hc : Continuous S :=
      ((holomorphicPartAt v).continuous.comp ((hf.fderiv_left hU).continuous hy)).congr
        fun _ ↦ holomorphicPartAt_apply _ _
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [hS] at hmean hvar
  rw [integral_sub hSi (integrable_const a), integral_const, Complex.real_smul] at hmean
  have ha : (∫ x, S x ∂μ) / (μ.real univ : ℂ) = a := by
    rw [sub_eq_zero.mp hmean, mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr measureReal_univ_pos.ne')]
  have hR (x : X) : -(localDDC (fun t ↦ g t x) y ![v,I • v]) / 2 =
      -(localDDC (fun t ↦ f t x) y ![v,I • v]) / 2 + localDDC L y ![v,I • v] / 2 := by
    dsimp only [g]
    rw [localDDC_const_add]
    change -(localDDC ((fun t ↦ f t x) - L) y ![v,I • v]) / 2 = _
    rw [localDDC_sub ((hf.contDiffAt hy x).of_le (by simp)) ((hL y hy).of_le (by simp)),
      ContinuousAlternatingMap.sub_apply]
    ring
  have hRi : Integrable (fun x ↦ -(localDDC (fun t ↦ f t x) y ![v,I • v]) / 2) μ :=
    ((hf.continuous_localDDC hU hy v).neg.div_const 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [ha, hvar]
  simp_rw [hR]
  rw [integral_add hRi (integrable_const _), integral_const, smul_eq_mul]

end LeanGeometry.Kahler.IsSmoothFamilyOn
