module

public import LeanGeometry.Geometry.Complex.AnalyticGermCancellation
public import LeanGeometry.Analysis.AnalyticCircleAverage
import LeanGeometry.Geometry.Complex.AnalyticLineNonvanishing
import LeanGeometry.Analysis.TranslatedDisc
import LeanGeometry.Analysis.CauchyOffZeros
import Mathlib.Analysis.Analytic.Constructions

/-! # Local bounded extension across the zeros of a nonzero analytic germ -/

public section
namespace LeanGeometry

open Filter Metric Set Topology

/-- A bounded holomorphic germ on the complement of the zeros of a
nonzero analytic germ extends near the base point. The extension is
unique as a germ. -/
theorem exists_analyticAt_of_bounded_off_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {c : E} {h f : E → ℂ} {M : ℝ}
    (hh : AnalyticAt ℂ h c) (hn : ¬ (∀ᶠ y in 𝓝 c, h y = 0))
    (hf : ∀ᶠ y in 𝓝 c, h y ≠ 0 → AnalyticAt ℂ f y ∧ ‖f y‖ ≤ M) :
    ∃ F : E → ℂ, AnalyticAt ℂ F c ∧ (∀ᶠ y in 𝓝 c, h y ≠ 0 → F y = f y) ∧
      ∀ G : E → ℂ, AnalyticAt ℂ G c → (∀ᶠ y in 𝓝 c, h y ≠ 0 → G y = f y) →
        G =ᶠ[𝓝 c] F := by
  obtain ⟨v, hv⟩ := exists_eventually_ne_zero_along_line_of_analyticAt hh hn
  let U := {y | AnalyticAt ℂ h y ∧ (h y ≠ 0 → AnalyticAt ℂ f y ∧ ‖f y‖ ≤ M)}
  have hu : U ∈ 𝓝 c := hh.eventually_analyticAt.and hf
  have hc : ContinuousOn h U := fun _ hy ↦ hy.1.continuousAt.continuousWithinAt
  obtain ⟨r, hr, he⟩ := exists_closedBall_eventually_ne_zero_sphere hu hc hv
  let L := fun y : E ↦ ∮ t in C(0, r), t⁻¹ • f (y + t • v)
  have ha : AnalyticAt ℂ L c := by
    refine analyticAt_circleIntegral_inv_smul_add_smul hr fun t ht ↦ ?_
    exact ((he.self_of_nhds.1 t (sphere_subset_closedBall ht)).2 (he.self_of_nhds.2 t ht)).1
  let b : ℂ := 2 * Real.pi * Complex.I
  have hb : b ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  let F := fun y ↦ b⁻¹ * L y
  have hF : AnalyticAt ℂ F c := analyticAt_const.mul ha
  have hEq : ∀ᶠ y in 𝓝 c, h y ≠ 0 → F y = f y := by
    filter_upwards [he] with y hy hny
    let u := fun t : ℂ ↦ y + t • v
    have ha' (t : ℂ) : AnalyticAt ℂ u t :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have hd : AnalyticOnNhd ℂ (h ∘ u) (closedBall (0 : ℂ) r) :=
      fun t ht ↦ (hy.1 t ht).1.comp (f := u) (ha' t)
    have hval := circleIntegral_inv_smul_eq_of_analyticAt_off_zeros (f := f ∘ u) (M := M) hr hd
      (by simpa [u] using hny) hy.2
      (fun t ht ht' ↦ ⟨((hy.1 t ht).2 ht').1.comp (f := u) (ha' t), ((hy.1 t ht).2 ht').2⟩)
    have hl : L y = b * f y := by
      simpa only [L, b, Function.comp_apply, u, zero_smul, add_zero, smul_eq_mul] using hval
    exact (congrArg (b⁻¹ * ·) hl).trans (inv_mul_cancel_left₀ hb _)
  refine ⟨F, hF, hEq, fun G hG heq ↦ eventuallyEq_of_analyticAt_of_eq_off_zero hh hn hG hF ?_⟩
  filter_upwards [heq, hEq] with y hy hy' hz
  exact (hy hz).trans (hy' hz).symm

end LeanGeometry
