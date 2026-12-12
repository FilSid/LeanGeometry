module

public import LeanGeometry.GMT.QValued.DLSWeakTrace
import LeanGeometry.GMT.QValued.DLSTraceBall
import LeanGeometry.GMT.QValued.DLSBanachProbe
import LeanGeometry.GMT.QValued.DLSJoin
import Mathlib.Topology.MetricSpace.Holder
import LeanGeometry.GMT.QValued.DLSDenseGradientLimit
import LeanGeometry.GMT.QValued.DLSEmbedHolder
import LeanGeometry.GMT.QValued.LipschitzSobolev
import LeanGeometry.GMT.QValued.HirschRetraction
import TauCeti.MeasureTheory.Integral.NormRpow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The mixed-exponent reading of DLS Proposition 2.10

On p. 25 of *Q-valued functions revisited*, (2.10) prints a fixed-trace
W¹,² class while the following line refers to weak W¹,ᵖ convergence.
For the same-exponent interpretation, `DLSWeakConvergence.trace_closed`
proves preservation of the trace for p > 1.

Reading both exponents literally introduces a separate obstruction.
On (−1,1) take one real sheet with value max(|x|,1/(k+1))^(1/3).
The boundary values are all 1. The common derivative majorant is in
L^(4/3), but the limit |x|^(1/3) fails to be 1/2-Hölder at zero.
The trace persists while membership in W¹,² fails.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Bornology Set Metric
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric

local notation "X" => Source 1
local notation "Y" => Sym ℝ 1
local notation "U" => ball (0:X) 1
local notation "Ω" => Opens.mk U isOpen_ball
local notation "μ" => volume.restrict U
local notation "p₀" => ((4:ℝ≥0∞)/3)
local notation "α" => (1/3:ℝ)

namespace MixedTrace

private def level (k : ℕ) := 1 / ((k:ℝ)+1)
private def cut (s : ℝ) (x : X) : Y := Sym.replicate 1 ((max ‖x‖ s)^α)
private def weight (x : X) : ℝ := (‖x‖ / 2)^(α-1)

private theorem level_pos (k : ℕ) : 0 < level k := by unfold level; positivity

private theorem level_le (k : ℕ) : level k ≤ 1 := by
  unfold level
  exact (div_le_one (by positivity)).mpr (by simp)

private theorem p_gt : 1 < p₀ := by
  rw [ENNReal.lt_div_iff_mul_lt (by simp) (by simp)]
  norm_num

private theorem p_lt : p₀ < 2 := by
  rw [ENNReal.div_lt_iff (by simp) (by simp)]
  norm_num

private theorem domain : IsDLSLipschitzDomain (n:=0) Ω :=
  IsDLSLipschitzDomain.ball (n:=0) 0 1

private theorem cut_cont (s : ℝ) : Continuous (cut s) := by
  have hi : Isometry (Sym.replicate 1 : ℝ → Y) :=
    Isometry.of_dist_eq matchingDist_one_replicate
  exact hi.continuous.comp ((Real.continuous_rpow_const (q:=α)).comp
    (continuous_norm.max continuous_const))

private theorem cut_lip {s a : ℝ} (ha : 0 < a) {V : Set X}
    (hv : ∀ x ∈ V, a ≤ max ‖x‖ s) :
    LipschitzOnWith (a^(α-1)).toNNReal (cut s) V := by
  have h : LipschitzOnWith (a^(α-1)).toNNReal (fun x : ℝ => x^α) (Ici a) := by
    apply (convex_Ici a).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun x : ℝ => α * x^(α-1))
    · exact fun x hx => (Real.hasDerivAt_rpow_const (.inl (ha.trans_le hx).ne')).hasDerivWithinAt
    intro x hx
    have hx0 := ha.trans_le hx
    rw [← NNReal.coe_le_coe,coe_nnNorm,Real.norm_of_nonneg (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    exact (mul_le_of_le_one_left (by positivity : 0 ≤ x^(α-1)) (by norm_num : α ≤ 1)).trans
      (Real.rpow_le_rpow_of_nonpos ha hx (by norm_num))
  have hl : LipschitzWith 1 (fun x : X => ‖x‖) := by simpa using LipschitzWith.dist_left (0:X)
  have hm : LipschitzWith 1 (fun x : X => max ‖x‖ s) := by
    simpa using hl.max (LipschitzWith.const s)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  change matchingDist _ _ ≤ _
  rw [cut,cut,matchingDist_one_replicate]
  have h' := h.comp hm.lipschitzOnWith (show MapsTo _ V (Ici a) from hv)
  rw [mul_one] at h'
  exact h'.dist_le_mul x hx y hy

private theorem lip (k : ℕ) :
    LipschitzWith ((level k)^(α-1)).toNNReal (cut (level k)) := by
  exact lipschitzOnWith_univ.mp (cut_lip (level_pos k) fun _ _ => le_max_right _ _)

private theorem weight_mem : MemLp weight p₀ μ := by
  have hm : Measurable weight := by unfold weight; fun_prop
  apply (integrable_norm_rpow_iff hm.aestronglyMeasurable (zero_lt_one.trans p_gt).ne'
    ((p_lt.trans (by norm_num : (2:ℝ≥0∞) < ∞)).ne)).mp
  have hs : -(Module.finrank ℝ X : ℝ) < (α-1)*(p₀).toReal := by
    norm_num [Source,ENNReal.toReal_div]
  have h : IntegrableOn (fun x : X => ‖x‖ ^ ((α-1)*(p₀).toReal)) U volume :=
    TauCeti.integrableOn_norm_rpow_ball hs
  have he (x : X) : ‖weight x‖^(p₀).toReal = ‖x‖ ^ ((α-1)*(p₀).toReal) / 2 ^ ((α-1)*(p₀).toReal) := by
    rw [weight,Real.norm_of_nonneg (by positivity),← Real.rpow_mul (by positivity),
      Real.div_rpow (norm_nonneg _) (by norm_num)]
  simp_rw [he]
  exact h.integrable.div_const _

private theorem least (k : ℕ) :
    MemMetricSobolev U p₀ (cut (level k)) ∧
      ∃ b, IsLeastSobolevBound U p₀ (cut (level k)) b ∧
        ∀ j, b j ≤ᵐ[μ] weight := by
  have hf := (memMetricSobolev_of_lipschitz U isOpen_ball isBounded_ball
    (K:=((level k)^(α-1)).toNNReal) (u:=cut (level k)) (lip k).dist_le_mul p₀ p_gt.le).1
  obtain ⟨b,hb⟩ := hf.exists_least_bound isOpen_ball isBounded_ball
  refine ⟨hf,b,hb,fun j => hb.le_local_lipschitz isBounded_ball (lip k) weight_mem ?_ j⟩
  have hn : ∀ᵐ x : X ∂volume, x ≠ 0 := by simp [ae_iff]
  filter_upwards [ae_restrict_of_ae hn] with x hx
  have h₀ := norm_pos_iff.mpr hx
  refine ⟨(weight x).toNNReal,(Real.coe_toNNReal _ (by unfold weight; positivity)).le,
    {y : X | ‖x‖/2 < ‖y‖},(isOpen_lt continuous_const continuous_norm).mem_nhds
      (half_lt_self h₀),cut_lip (half_pos h₀) (fun y hy => ?_)⟩
  exact (show ‖x‖/2 < ‖y‖ from hy).le.trans (le_max_left _ _)


private theorem cut_diff (k : ℕ) (x : X) :
    matchingDist (cut (level k) x) (cut 0 x) ≤ (level k)^α := by
  rw [cut,cut,matchingDist_one_replicate,max_eq_left (norm_nonneg x),Real.dist_eq]
  rcases le_total (level k) ‖x‖ with h|h
  · rw [max_eq_left h,sub_self,abs_zero]
    exact Real.rpow_nonneg (level_pos k).le _
  rw [max_eq_right h,abs_of_nonneg (sub_nonneg.mpr
    (Real.rpow_le_rpow (norm_nonneg _) h (by norm_num : 0 ≤ α)))]
  exact sub_le_self _ (by positivity)

private theorem limit_sobolev : MemMetricSobolev U p₀ (cut 0) := by
  let : IsFiniteMeasure (μ) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hb : IsSobolevBound U p₀ (cut 0) (fun _ => weight) := by
    refine ⟨fun _ => ⟨weight_mem,.of_forall fun x => ?_⟩,fun T => ?_⟩
    · change 0 ≤ weight x
      unfold weight
      positivity
    have hc : Continuous (fun y => matchingDist (cut 0 y) T) :=
      (cut_cont 0).dist continuous_const
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0:X) 1).exists_bound_of_continuousOn hc.continuousOn
    have hm : MemLp (fun y => matchingDist (cut 0 y) T) p₀ μ := by
      apply MemLp.of_bound hc.aestronglyMeasurable C
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy using hC y (ball_subset_closedBall hy)
    refine ⟨hm,fun j => ?_⟩
    let u (k : ℕ) (x : X) := matchingDist (cut (level k) x) T
    have hd (k : ℕ) : ∃ g, MemLp g p₀ μ ∧ IsWeakPartial U (u k) g j ∧
        ∀ᵐ x ∂μ, |g x| ≤ weight x := by
      obtain ⟨_,b,hb,hb'⟩ := least k
      obtain ⟨g,hg,hw,ha⟩ := (hb.1.2 T).2 j
      refine ⟨g,hg,hw,?_⟩
      filter_upwards [ha,hb' j] with x hx hx' using hx.trans hx'
    apply dls_dominated_weak_partial_of_bound isBounded_ball p_gt.le weight_mem hd
      (fun k => ((least k).2.choose_spec.1.1.2 T).1)
      (C:=fun x => 1 + matchingDist (cut 0 x) T)
      ((integrable_const (1:ℝ)).add (hm.integrable p_gt.le))
    · intro k
      filter_upwards with x
      unfold u
      rw [abs_of_nonneg (show 0 ≤ matchingDist (cut (level k) x) T from dist_nonneg (x:=cut (level k) x) (y:=T))]
      refine (dist_triangle _ (cut 0 x) _).trans (add_le_add_left ((cut_diff k x).trans ?_) _)
      exact Real.rpow_le_one (level_pos k).le (level_le k) (by norm_num)
    · have hn : ∀ᵐ x : X ∂volume, x ≠ 0 := by simp [ae_iff]
      filter_upwards [ae_restrict_of_ae hn] with x hx
      refine tendsto_const_nhds.congr' ?_
      have hl : Tendsto level atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [hl.eventually (gt_mem_nhds (norm_pos_iff.mpr hx))] with k hk
      simp only [u,cut,max_eq_left (norm_nonneg x),max_eq_left hk.le]
  exact hb.memMetric p_gt.le

private theorem weak : DLSWeakConvergence U p₀ (fun k => cut (level k)) (cut 0) := by
  let : IsFiniteMeasure (μ) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  refine ⟨fun k => (least k).1,limit_sobolev,?_,?_⟩
  · have hl : Tendsto level atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have ha := ((Real.continuous_rpow_const (q:=α)).tendsto 0).comp hl
    have hp : Tendsto (fun k => (level k)^α) atTop (𝓝 0) := by
      simpa only [Function.comp_def,Real.zero_rpow (by norm_num : α ≠ 0)] using ha
    have hf : (μ) univ ^ (1/(p₀).toReal) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
    have ht := ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal hp) (Or.inr hf)
      tendsto_const_nhds (Or.inr ENNReal.ofReal_ne_top)
    rw [ENNReal.ofReal_zero,zero_mul] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) (fun k => ?_)
    have h : Continuous (fun x => matchingDist (cut (level k) x) (cut 0 x)) :=
      (cut_cont _).dist (cut_cont _)
    rw [← Real.eNorm_of_nonneg (Real.rpow_nonneg (level_pos k).le α),
      ← eLpNorm_const' _ (zero_lt_one.trans p_gt).ne'
        (p_lt.trans (by norm_num : (2:ℝ≥0∞) < ∞)).ne]
    apply eLpNorm_mono_ae h.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (show 0 ≤ matchingDist (cut (level k) x) (cut 0 x) from
      dist_nonneg (x:=cut (level k) x) (y:=cut 0 x)),
      Real.norm_of_nonneg (Real.rpow_nonneg (level_pos k).le α)]
    exact cut_diff k x
  · refine ⟨(eLpNorm weight p₀ μ).toNNReal,fun k => ?_⟩
    obtain ⟨_,b,hb,hh⟩ := least k
    refine ⟨b,hb,?_⟩
    have he : dlsGradientSize b = fun x => |b 0 x| := by
      funext x
      simp [dlsGradientSize,Real.sqrt_sq_eq_abs]
    rw [he,ENNReal.coe_toNNReal weight_mem.eLpNorm_ne_top]
    apply eLpNorm_mono_ae (hb.1.1 0).1.aestronglyMeasurable.norm
    filter_upwards [hh 0,(hb.1.1 0).2] with x hx hy
    simp only [Real.norm_eq_abs,abs_of_nonneg hy]
    exact hx.trans (le_abs_self _)


private theorem fails_two : ¬ MemMetricSobolev U 2 (cut 0) := by
  intro hf
  obtain ⟨C,hC,hh⟩ := dls_supercritical_holder isBounded_ball domain
    (p:=2) (by norm_num)
  obtain ⟨b,hb⟩ := hf.2.2
  obtain ⟨he,hle⟩ := hh _ _ (cut 0 0) hb
  have he' : (1 - (↑(0+1 : ℕ) : ℝ≥0∞) / 2).toReal = 1/2 := by
    rw [ENNReal.toReal_sub_of_le _ ENNReal.one_ne_top]
    · norm_num [ENNReal.toReal_div]
    rw [ENNReal.div_le_iff (by simp) (by simp)]
    norm_num
  rw [he'] at hle
  let K := max 1 (C * dlsSobolevSize Ω 2 (cut 0) b (cut 0 0))
  have hK : 1 ≤ K := le_max_left _ _
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have ho : HolderOnWith ⟨K,hK'.le⟩ ⟨1/2,by norm_num⟩ (dlsEssentialRep (cut 0)) U := by
    apply HolderOnWith.of_dist_le
    intro x hx y hy
    exact (hle x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg dist_nonneg _))
  have hEq := Measure.eqOn_of_ae_eq he (cut_cont 0).continuousOn
    (ho.continuousOn (by exact NNReal.coe_pos.mp (show (0:ℝ) < 1/2 by norm_num)))
    (by rw [(Ω).isOpen.interior_eq]; exact subset_closure)
  let t : ℝ := 1/(2*K)
  have ht : 0 < t := by unfold t; positivity
  have hlt : t < 1 := (div_lt_one (by positivity : 0 < 2*K)).mpr (by linarith)
  let x : X := EuclideanSpace.single 0 (t^6)
  have hx : ‖x‖ = t^6 := by simp [x,Real.norm_of_nonneg (show 0 ≤ t^6 by positivity)]
  have hxm : x ∈ U := by rw [mem_ball,dist_zero_right,hx]; exact pow_lt_one₀ ht.le hlt (by norm_num)
  have h0 : (0:X) ∈ U := mem_ball_self zero_lt_one
  have h : matchingDist (cut 0 x) (cut 0 0) ≤ K * dist x 0 ^ (1/2:ℝ) := by
    rw [hEq hxm,hEq h0]
    exact (hle x hxm 0 h0).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg dist_nonneg _))
  have h2 : (t^6)^α = t^2 := by
    rw [← Real.rpow_natCast_mul ht.le]
    norm_num
  have h3 : (t^6)^(1/2:ℝ) = t^3 := by
    rw [← Real.rpow_natCast_mul ht.le]
    norm_num
  rw [cut,cut,matchingDist_one_replicate,max_eq_left (norm_nonneg _),norm_zero,max_self,
    Real.zero_rpow (by norm_num : α ≠ 0),dist_zero_right,dist_zero_right,hx,h2,h3,
    Real.norm_of_nonneg (sq_nonneg _)] at h
  have hkt : K*t = 1/2 := by unfold t; field_simp
  rw [show K * t^3 = (K*t)*t^2 by ring,hkt] at h
  linarith [sq_pos_of_pos ht]

private theorem boundary {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ) :
    MemMetricSobolev U p (cut (level k)) ∧
    HasSobolevTraceAt Ω p (cut (level k)) (fun _ => Sym.replicate 1 1) := by
  have hf := (memMetricSobolev_of_lipschitz U isOpen_ball isBounded_ball
    (K:=((level k)^(α-1)).toNNReal) (u:=cut (level k)) (lip k).dist_le_mul p Fact.out).1
  obtain ⟨a,ha,_⟩ := domain.trace_exists_at isBounded_ball hf
  have ht : HasSobolevTraceAt Ω p (cut (level k)) (cut (level k)) := by
    refine ha.congr_boundary (boundary_ae_eq_iff_probes.mpr fun T => ?_)
    exact (ha.2.2 T).unique (hasBallAverageTrace_of_continuousOn (dls_ae_frontier Ω)
      ((cut_cont _).dist continuous_const).continuousOn)
  refine ⟨hf,ht.congr_boundary ?_⟩
  filter_upwards [dls_ae_frontier Ω] with x hx
  have hn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hx)
  rw [cut,hn,max_eq_left (level_le k),Real.one_rpow]

end MixedTrace
open MixedTrace in
/-- Mixed-exponent counterexample to the literal reading of (2.10).
For p = 4/3 > 1 the limit has the same trace in W¹,ᵖ. It lies outside
the W¹,² class even though each member of the sequence belongs to it. -/
theorem dls_mixed_trace_counterexample :
    ∃ (V : Opens X) (u : ℕ → X → Y) (f : X → Y),
      IsBounded (V : Set X) ∧ IsConnected (V : Set X) ∧ IsDLSLipschitzDomain (n:=0) V ∧
      1 < p₀ ∧ p₀ < 2 ∧ DLSWeakConvergence V p₀ u f ∧
      (∀ k, Continuous (u k) ∧ MemMetricSobolev V 2 (u k) ∧
        HasSobolevTrace V (u k) (fun _ => Sym.replicate 1 1) ∧
        HasSobolevTraceAt V p₀ (u k) (fun _ => Sym.replicate 1 1)) ∧
      Continuous f ∧ HasSobolevTraceAt V p₀ f (fun _ => Sym.replicate 1 1) ∧
      ¬ MemMetricSobolev V 2 f := by
  let : Fact (1 ≤ p₀) := ⟨p_gt.le⟩
  exact ⟨Ω,_,_,isBounded_ball,(convex_ball _ _).isConnected (nonempty_ball.mpr zero_lt_one),
    domain,p_gt,p_lt,weak,fun k => ⟨cut_cont _,(boundary (p:=2) k).1,
      (boundary (p:=2) k).2,(boundary (p:=p₀) k).2⟩,cut_cont _,
    weak.trace_closed domain isBounded_ball p_gt (fun k => (boundary (p:=p₀) k).2),fails_two⟩

end LeanGeometry.QValued
