module

public import LeanGeometry.Ilmanen1995.SmoothRadialCutoff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # A compactly supported dyadic potential and averaging kernel -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff NNReal Topology

namespace SurfaceSchauder

open MeasureTheory
open scoped InnerProductSpace

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)

/-- The kernel K and the radial test ψ are coupled so that the frozen
operator applied to ψ is the difference of two successive averages.
The middle profile is the radial coefficient of the flux. -/
private structure Profiles where
  K : ℝ → ℝ
  b : ℝ → ℝ
  ψ : ℝ → ℝ
  hK : ContDiff ℝ ∞ K
  hb : ContDiff ℝ ∞ b
  hψ : ContDiff ℝ ∞ ψ
  pos : ∃ s > 0, 0 < K s
  nonneg : ∀ s, 0 ≤ K s
  outside : ∀ s > 1, K s = 0 ∧ b s = 0 ∧ ψ s = 0
  gradient : ∀ s, deriv ψ s = b s/2
  flux : ∀ s, 2*b s + 2*s*deriv b s = K s - 4*K (4*s)

private theorem profiles_exist : Nonempty Profiles := by
  obtain ⟨χ,hχ,_,h1,h0,hd⟩ := exists_smooth_antitone_cutoff (show (1/2:ℝ) < 1 by norm_num)
  let K (s : ℝ) := -deriv χ s
  let b (s : ℝ) := (χ (4*s) - χ s)/(2*s)
  let ψ (s : ℝ) := ∫ u in (1:ℝ)..s, b u/2
  obtain ⟨hχd,hχ'⟩ := contDiff_infty_iff_deriv.mp hχ
  have hb : ContDiff ℝ ∞ b := by
    rw [contDiff_iff_contDiffAt]
    intro s
    by_cases hs : s = 0
    · subst s
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num)] with t ht
      dsimp [b]
      rw [h1 _ (by linarith),h1 _ (by linarith),sub_self,zero_div]
    · exact ((hχ.comp (contDiff_const.mul contDiff_id) |>.sub hχ).contDiffAt).div
        (contDiffAt_const.mul contDiffAt_id) (by dsimp; positivity)
  have hψd (s : ℝ) : HasDerivAt ψ (b s/2) s := by
    have hc := hb.continuous.div_const 2
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hdψ : deriv ψ = fun s ↦ b s / 2 := funext fun s ↦ (hψd s).deriv
  have hψ : ContDiff ℝ ∞ ψ :=
    contDiff_infty_iff_deriv.mpr ⟨fun s ↦ (hψd s).differentiableAt,
      by rw [hdψ]; exact hb.div_const 2⟩
  refine ⟨K,b,ψ,hχ'.neg,hb,hψ,?_,fun s ↦ neg_nonneg.mpr (hd s),?_,congrFun hdψ,?_⟩
  · obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope χ (show (1/2:ℝ) < 1 by norm_num)
      hχ.continuous.continuousOn hχd.differentiableOn
    refine ⟨s,by linarith [hs.1],?_⟩
    unfold K
    rw [he,h0 _ le_rfl,h1 _ le_rfl]
    norm_num
  · intro s hs
    have he : χ =ᶠ[𝓝 s] (fun _ ↦ 0) := by
      filter_upwards [lt_mem_nhds hs] with t ht
      exact h0 _ ht.le
    have hz (t : ℝ) (ht : 1 ≤ t) : b t = 0 := by
      unfold b
      rw [h0 (4*t) (by linarith),h0 _ ht,sub_self,zero_div]
    refine ⟨by simp [K,he.deriv_eq],hz s hs.le,?_⟩
    apply intervalIntegral.integral_zero_ae
    filter_upwards with t ht
    rw [uIoc_of_le hs.le] at ht
    rw [hz _ ht.1.le,zero_div]
  · intro s
    have he : (fun t ↦ 2*t*b t) = (fun t ↦ χ (4*t) - χ t) := by
      funext t
      by_cases ht : t = 0
      · simp [ht]
      exact mul_div_cancel₀ _ (by positivity)
    have hl := (((hasDerivAt_id' s).const_mul (2:ℝ)).mul
      ((hb.differentiable (by simp)) s).hasDerivAt)
    have hr := ((hχd (4*s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_mul (4:ℝ))).sub
      (hχd s).hasDerivAt
    change HasDerivAt (fun t ↦ 2*t*b t) _ s at hl
    rw [he] at hl
    have := hl.unique hr
    unfold K
    linarith

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
