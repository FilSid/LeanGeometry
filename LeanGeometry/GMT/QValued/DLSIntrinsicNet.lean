module

public import LeanGeometry.GMT.QValued.Sobolev
public import LeanGeometry.GMT.QValued.MatchingTopology
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# A finite net and a least Lᵖ radius

Euclidean labels give uniformly bounded covers of matching balls.
No map in the reverse direction, choosing labels continuously or
embedding the metric space into a normed vector space, is needed.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {n Q : ℕ} {M Y : Type*} [MeasurableSpace M] [MetricSpace Y]
  {μ : Measure M} [IsFiniteMeasure μ] {p : ℝ≥0∞} {f : M → Y}
local notation "Z" => Sym (Source n) Q

/-- Uniform finite cover of a matching ball by smaller matching balls. -/
theorem dls_matching_net (n Q : ℕ) :
    ∃ N : ℕ, ∀ (T : Sym (Source n) Q) (r : ℝ), 0 < r →
      ∃ v : Fin N → Sym (Source n) Q, ∀ S, dist S T ≤ 4*r → ∃ i, dist S (v i) ≤ r/4 := by
  let H := PiLp 2 (fun _ : Fin Q => Source n)
  obtain ⟨s,_,hs,hcover⟩ := (isCompact_closedBall (0:H) 4).finite_cover_balls
    (show (0:ℝ) < 1/4 by norm_num)
  let := hs.fintype
  let e := Fintype.equivFin s
  refine ⟨Fintype.card s,fun T r hr => ?_⟩
  let a : H := WithLp.toLp 2 (sheets T)
  refine ⟨fun i => forgetLabels (a + r • (e.symm i).val),fun S hS => ?_⟩
  rw [← mem_closedBall,← forgetLabels_image_closedBall] at hS
  obtain ⟨b,hb,rfl⟩ := hS
  let x := r⁻¹ • (b-a)
  have hx : x ∈ closedBall (0:H) 4 := by
    rw [mem_closedBall,dist_zero_right]
    unfold x
    rw [norm_smul,Real.norm_of_nonneg (by positivity),← dist_eq_norm,inv_mul_le_iff₀ hr,mul_comm]
    exact hb
  obtain ⟨z,hz,hz'⟩ := mem_iUnion₂.mp (hcover hx)
  refine ⟨e ⟨z,hz⟩,?_⟩
  simp only [Equiv.symm_apply_apply]
  refine (forgetLabels_lipschitz.dist_le_mul _ _).trans ?_
  rw [NNReal.coe_one,one_mul]
  have he : b = a + r • x := by unfold x; rw [smul_inv_smul₀ hr.ne',add_sub_cancel]
  rw [he,dist_add_left,dist_smul₀,Real.norm_of_nonneg hr.le]
  exact (mul_le_mul_of_nonneg_left (mem_ball.mp hz').le hr.le).trans_eq (by ring)

local notation "W" => (μ.real univ ^ p.toReal⁻¹)

private theorem radius_triangle (hp : 1 ≤ p) (hμ : μ ≠ 0)
    (hf : ∀ T, MemLp (fun x => dist (f x) T) p μ) (A B : Y) :
    lpNorm (fun x => dist (f x) A) p μ ≤
    lpNorm (fun x => dist (f x) B) p μ + dist A B * W := by
  have h := memLp_const (μ:=μ) (p:=p) (dist A B)
  refine (lpNorm_mono_real ((hf B).add h) ?_).trans ((lpNorm_add_le (hf B) hp).trans_eq ?_)
  · intro x
    rw [Real.norm_of_nonneg dist_nonneg]
    exact dist_triangle_right _ _ _
  rw [lpNorm_const (zero_lt_one.trans_le hp).ne' hμ,Real.norm_of_nonneg dist_nonneg]

/-- A center minimizing the Lᵖ radius exists in every nonempty proper target. -/
theorem dls_least_lp_radius [ProperSpace Y] [Nonempty Y] (hp : 1 ≤ p) (hμ : μ ≠ 0)
    (hf : ∀ T, MemLp (fun x => dist (f x) T) p μ) :
    ∃ T, ∀ S, lpNorm (fun x => dist (f x) T) p μ ≤ lpNorm (fun x => dist (f x) S) p μ := by
  let L (T : Y) := lpNorm (fun x => dist (f x) T) p μ
  have hW : 0 < W := Real.rpow_pos_of_pos
    (ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hμ).ne' (measure_ne_top _ _)) _
  have hL : LipschitzWith ⟨W,hW.le⟩ L := by
    apply LipschitzWith.of_dist_le_mul
    intro A B
    have h := radius_triangle hp hμ hf A B
    have h' := radius_triangle hp hμ hf B A
    rw [dist_comm B A] at h'
    change dist (L A) (L B) ≤ W * dist A B
    rw [Real.dist_eq,abs_le]
    unfold L
    constructor <;> linarith
  obtain ⟨T⟩ := ‹Nonempty Y›
  let r := 2 * L T / W
  have hr : 0 ≤ r := div_nonneg (mul_nonneg (by norm_num) lpNorm_nonneg) hW.le
  obtain ⟨A,_,ha⟩ := (isCompact_closedBall T r).exists_isMinOn
    ⟨T,mem_closedBall_self hr⟩ hL.continuous.continuousOn
  refine ⟨A,fun B => ?_⟩
  by_cases hB : B ∈ closedBall T r
  · exact ha hB
  refine (ha (mem_closedBall_self hr)).trans ?_
  have h : dist B T * W ≤ L B + L T := by
    have hh : lpNorm (fun _ : M => dist B T) p μ ≤ L B + L T := by
      refine (lpNorm_mono_real ((hf B).add (hf T)) ?_).trans (lpNorm_add_le (hf B) hp)
      intro x
      rw [Real.norm_of_nonneg dist_nonneg]
      exact dist_triangle_left _ _ _
    rwa [lpNorm_const (zero_lt_one.trans_le hp).ne' hμ,Real.norm_of_nonneg dist_nonneg] at hh
  have h' : 2 * L T < dist B T * W :=
    (div_lt_iff₀ hW).mp (lt_of_not_ge (mt mem_closedBall.mpr hB))
  change L T ≤ L B
  linarith

end LeanGeometry.QValued
