module

public import LeanGeometry.GMT.QValued.DLSRadialLebesgue
public import LeanGeometry.GMT.QValued.DLSInteriorDensity
import LeanGeometry.GMT.QValued.DLSMetricTraceAll
import LeanGeometry.GMT.QValued.DLSApproxDiffLocal

/-!
# Interior density limits of spherical data at either boundary of a shell
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff Topology

variable {m : ℕ}
local notation "X" => Source m
local notation "S" => (sphere (0 : X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
open TopologicalSpace
attribute [local instance] matchingMetric

variable [NeZero m] {a R r : ℝ} {Ω : Set (Source m)} {x : Source m}

private theorem cap_ratio (h : IsDLSShell x a R Ω) (_hr : 0 < r) (hr' : r = a ∨ r = R)
    (θ : S) {s : ℝ} (hs : 0 < s) (hst : s < R-a) :
    0 < volume.real (ball (x + r • θ.val) s ∩ Ω) ∧
    volume.real (closedBall (x + r • θ.val) s) ≤
      2^m * volume.real (ball (x + r • θ.val) s ∩ Ω) := by
  obtain ⟨t,ht,ht',he⟩ : ∃ t, a + s/2 ≤ t ∧ t ≤ R - s/2 ∧ |t-r| = s/2 := by
    rcases hr' with rfl|rfl
    · exact ⟨r + s/2,le_rfl,by linarith,by rw [add_sub_cancel_left,abs_of_pos (by positivity)]⟩
    · exact ⟨r - s/2,by linarith,le_rfl,by rw [sub_right_comm,sub_self,zero_sub,abs_neg,
        abs_of_pos (by positivity)]⟩
  let y := x + t • θ.val
  have hy : dist y x = t := dls_dist_polar x (by linarith [h.nonneg]) θ
  have hy' : dist y (x + r • θ.val) = s/2 := by
    rw [show y = _ from rfl, dist_add_left,dist_eq_norm,← sub_smul,norm_smul,
      Real.norm_eq_abs,he,norm_eq_of_mem_sphere,mul_one]
  have hsub : ball y (s/2) ⊆ ball (x + r • θ.val) s ∩ Ω := by
    intro z hz
    rw [mem_ball] at hz
    refine ⟨mem_ball.mpr (by linarith [dist_triangle z y (x + r • θ.val)]),?_⟩
    have hl : a < dist z x := by linarith [dist_triangle y z x,dist_comm z y]
    have hu : dist z x < R := by linarith [dist_triangle z y x]
    exact (dls_center_add_direction x z) ▸
      (h.polar (h.nonneg.trans_lt hl) (dlsDirection x z)).mpr ⟨hl,hu⟩
  have hm := measureReal_mono (μ := volume) hsub
    ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hp : 0 < volume.real (ball y (s/2)) :=
    ENNReal.toReal_pos (measure_ball_pos volume y (by positivity : 0 < s/2)).ne'
      measure_ball_lt_top.ne
  refine ⟨hp.trans_le hm,le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity))⟩
  rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,
    Measure.addHaar_real_closedBall volume _ hs.le,
    Measure.addHaar_real_closedBall volume y (by positivity : 0 ≤ s/2)]
  simp only [Source,finrank_euclideanSpace_fin,div_pow]
  exact le_of_eq (by field_simp)

/-- At either edge, ordinary Lebesgue differentiation implies the cap limit. -/
theorem IsDLSShell.density_of_lebesgue (h : IsDLSShell x a R Ω)
    (hr : 0 < r) (hr' : r = a ∨ r = R) (θ : S) {u : X → ℝ}
    (hu : LocallyIntegrable u volume) {b : ℝ}
    (ht : Tendsto (fun s => ⨍ y in closedBall (x + r • θ.val) s, ‖u y - b‖)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto u (dlsInteriorDensity ⟨Ω,h.isOpen⟩ (x + r • θ.val)) (𝓝 b) := by
  let z := x + r • θ.val
  have hi (s : ℝ) := hu.integrableOn_isCompact (isCompact_closedBall z s)
  apply dlsInteriorDensity_tendsto_local
    (fun s _ => (hi s).mono_set (inter_subset_left.trans ball_subset_closedBall))
  have hlim := ht.const_mul ((2:ℝ)^m)
  rw [mul_zero] at hlim
  have h₀ : Tendsto (fun _ : ℝ => (0:ℝ)) (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₀ hlim
    (Eventually.of_forall fun s => average_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (sub_pos.mpr h.lt))] with s hs hs'
  have hs0 : 0 < s := hs
  obtain ⟨hp,hv⟩ := cap_ratio h hr hr' θ hs0 hs'
  have hc : 0 < volume.real (closedBall z s) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume z hs0).ne' measure_closedBall_lt_top.ne
  have hi' : IntegrableOn (fun y => ‖u y - b‖) (closedBall z s) :=
    ((hi s).sub (integrableOn_const measure_closedBall_lt_top.ne)).norm
  have hi'' := setIntegral_mono_set hi' (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun w (hw : w ∈ Metric.ball z s ∩ Ω) => ball_subset_closedBall hw.1)
  simp only [Real.norm_eq_abs] at hi'' ⊢
  rw [setAverage_eq,setAverage_eq,smul_eq_mul,smul_eq_mul,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hi'' (inv_pos.mpr hp).le).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => abs_nonneg _)
  rw [← div_eq_mul_inv,inv_le_iff_one_le_mul₀ hp,div_mul_eq_mul_div,le_div_iff₀ hc]
  rwa [one_mul]

/-- The radial extension has the prescribed density limit for almost every
direction at either radius, without continuity of the boundary data. -/
theorem IsDLSShell.radial_density (h : IsDLSShell x a R Ω) (hr : 0 < r) (hr' : r = a ∨ r = R)
    {Q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : S → Sym E Q} (hu : MemSphereSobolev 2 u) :
    ∀ᵐ θ : S ∂σ, Tendsto (u ∘ dlsDirection x)
      (dlsInteriorDensity ⟨Ω,h.isOpen⟩ (x + r • θ.val)) (𝓝 (u θ)) := by
  let : ProperSpace (Sym E Q) := matching_properSpace
  let : Nonempty (Sym E Q) := ⟨Sym.replicate Q 0⟩
  let T := TopologicalSpace.denseSeq (Sym E Q)
  have hT : DenseRange T := TopologicalSpace.denseRange_denseSeq _
  obtain ⟨hp,_,_,hb⟩ := hu
  have hi (i : ℕ) := ((hb.2 (T i)).1.integrable hp)
  filter_upwards [ae_all_iff.mpr fun i => dls_ae_lebesgue_polar x hr (hi i)] with θ ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨i,hi'⟩ := hT.exists_dist_lt (u θ) (half_pos hε)
  have hlim := h.density_of_lebesgue hr hr' θ (dls_radial_locallyIntegrable x (hi i)) (ht i)
  filter_upwards [hlim.eventually (gt_mem_nhds hi')] with y hy
  change dist (u (dlsDirection x y)) (T i) < ε/2 at hy
  exact (dist_triangle_right (u (dlsDirection x y)) (u θ) (T i)).trans_lt
    (by simpa using add_lt_add hy hi')

end LeanGeometry.QValued
