module

public import LeanGeometry.GMT.QValued.DLSPoincareDomain
import LeanGeometry.GMT.QValued.DLSApprox
import LeanGeometry.GMT.QValued.DLSTraceBall
import LeanGeometry.GMT.QValued.DLSTheorem08

/-! # A target-dimension independent center on the unit ball

Use Proposition 2.5 at a level proportional to the gradient norm. The
Lipschitz approximation maps at least half the ball into a ball of
controlled radius about the image of the origin.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace Bornology
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric

variable {d n Q : ℕ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "Z" => Sym (Source n) Q
local notation "B" => (Opens.mk (ball (0:X) 1) isOpen_ball)
local notation "U" => ball (0:X) 1
local notation "ν" => volume.restrict (ball (0:X) 1)

private theorem higher_level {D V : ℝ} (hD : 0 ≤ D) (hV : 0 < V) :
    ∃ L : ℝ, 0 < L ∧ ∀ s v : ℝ, 0 < s →
      (L*s)^2 * v ≤ D*s^2 → v ≤ V/2 := by
  let L := Real.sqrt (D / (V/2)) + 1
  have hL : 0 < L := by unfold L; positivity
  have h : D / (V/2) ≤ L^2 := by
    have := Real.sq_sqrt (show 0 ≤ D/(V/2) by positivity)
    unfold L
    nlinarith only [this,Real.sqrt_nonneg (D/(V/2))]
  refine ⟨L,hL,fun s v hs hv => ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (L*s)^2 by positivity)
  exact hv.trans ((mul_le_mul_of_nonneg_right ((div_le_iff₀ (half_pos hV)).mp h)
    (sq_nonneg s)).trans_eq (by ring))

private theorem bound_bad {A C t : ℝ≥0} {M : Set X} {b : Fin (d+1) → X → ℝ}
    (hm : MemLp (dlsGradientSize b) 2 ν)
    (h : (t:ℝ≥0∞)^(2:ℝ≥0∞).toReal * (ν) M ≤
      (A:ℝ≥0∞)*(C:ℝ≥0∞)^(2:ℝ≥0∞).toReal *
        ∫⁻ x, ‖Real.sqrt (∑ j, (b j x)^2)‖ₑ^(2:ℝ≥0∞).toReal ∂ν) :
    (t:ℝ)^2 * (ν).real M ≤ A*C^2*(eLpNorm (dlsGradientSize b) 2 ν).toReal^2 := by
  have hn : (eLpNorm (dlsGradientSize b) 2 ν)^(2:ℝ≥0∞).toReal =
      ∫⁻ x, ‖Real.sqrt (∑ j, (b j x)^2)‖ₑ^(2:ℝ≥0∞).toReal ∂ν := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hm.aestronglyMeasurable,one_div,ENNReal.rpow_inv_rpow (by norm_num)]
    rfl
  rw [← hn] at h
  have hfin := hm.eLpNorm_ne_top
  have ht := ENNReal.toReal_mono (by finiteness) h
  simpa only [ENNReal.toReal_ofNat,ENNReal.toReal_mul,← ENNReal.toReal_rpow,Real.rpow_two,ENNReal.coe_toReal,measureReal_def] using ht

theorem dls_uniform_good_center (Q : ℕ) [NeZero Q] :
    ∃ L : ℝ, 0 < L ∧ ∀ (n : ℕ) (f : X → Sym (Source n) Q)
      (b : Fin (d+1) → X → ℝ) (s : ℝ), 0 < s →
      MemMetricSobolev U 2 f → IsLeastSobolevBound U 2 f b →
      (eLpNorm (dlsGradientSize b) 2 ν).toReal ≤ s →
      ∃ T, (ν).real univ/2 ≤ (ν).real {x | matchingDist (f x) T ≤ L*s} := by
  obtain ⟨C,A,_,_,h⟩ := dls_proposition_2_5 (Ω := B) isBounded_ball
    ((convex_ball (0:X) 1).isConnected (nonempty_ball.mpr one_pos))
    (IsDLSLipschitzDomain.ball (n := d) 0 1) Q (NeZero.pos Q)
  have hV : 0 < (ν).real univ := by
    rw [measureReal_restrict_apply_univ,measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨L,hL,hcut⟩ := higher_level (show 0 ≤ (A:ℝ)*(C:ℝ)^2 by positivity) hV
  refine ⟨L,hL,fun n f b s hs hf hb hsize => ?_⟩
  obtain ⟨a,ha,h'⟩ := h n 2 (by norm_num) (by norm_num) f hf
  let t : ℝ≥0 := ⟨L*s,by positivity⟩
  obtain ⟨g,hg,hbad,_⟩ := h' t
  have hm : MemLp (dlsGradientSize a) 2 ν := ha.1.memLp_gradientSize (Ω := B)
  have he : dlsGradientSize a =ᵐ[ν] dlsGradientSize b := by
    filter_upwards [ae_all_iff.mpr (ha.ae_eq hb)] with x hx
    simp only [dlsGradientSize,hx]
  have hh := bound_bad hm hbad
  rw [eLpNorm_congr_ae he] at hh
  have hsmall := hcut s _ hs (hh.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ENNReal.toReal_nonneg hsize 2) (by positivity)))
  refine ⟨g 0,?_⟩
  let S' := {x | matchingDist (f x) (g 0) ≤ L*s}
  have hsub : U ⊆ dlsMismatch f g ∪ S' := by
    intro x hx
    by_cases hfg : f x = g x
    · right
      change matchingDist (f x) (g 0) ≤ (t:ℝ)
      rw [hfg]
      exact (hg.dist_le_mul x 0).trans
        (mul_le_of_le_one_right t.coe_nonneg (mem_ball.mp hx).le)
    · exact Or.inl hfg
  let : IsFiniteMeasure (ν) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hle := (measureReal_mono (μ := ν) hsub).trans (measureReal_union_le _ _)
  have heq : (ν).real U = (ν).real univ := by
    rw [measureReal_restrict_apply_univ,measureReal_def,Measure.restrict_apply_self,measureReal_def]
  rw [heq] at hle
  change (ν).real univ / 2 ≤ (ν).real S'
  linarith only [hle,hsmall]

end LeanGeometry.QValued
