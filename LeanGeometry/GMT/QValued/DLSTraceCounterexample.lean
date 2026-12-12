module

public import LeanGeometry.GMT.QValued.DLSWeakTrace
import LeanGeometry.GMT.QValued.DLSTraceBall
import LeanGeometry.GMT.QValued.DLSMorreyCounterexample
import LeanGeometry.GMT.QValued.DLSBanachProbe
import LeanGeometry.GMT.QValued.LipschitzSobolev
import LeanGeometry.GMT.QValued.HirschRetraction
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-! # A fixed trace is lost under Definition 2.9 at p = 1

On the interval (0,2), the one-sheet maps max(1 − kx, 0) have the same
boundary values 1 and 0. Their L¹ gradients stay bounded and they converge
to zero in L¹. Even the approximants and limit belong to W¹,², so the
counterexample also addresses the printed exponent in (2.10).
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Bornology Set Metric
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric
local notation "X" => Source 1
local notation "Y" => Sym ℝ 1
private def center : X := EuclideanSpace.single 0 1
private def interval : Opens X := ⟨ball center 1,isOpen_ball⟩
private def zeroMap (_ : X) : Y := Sym.replicate 1 0
local notation "𝓥" => volume.restrict (interval : Set X)

private theorem dom : IsDLSLipschitzDomain (n := 0) interval :=
  IsDLSLipschitzDomain.ball (n := 0) center 1

private theorem cone_bound {k : ℝ} (hk : 0 < k) {c : ℝ} (hc : 0 ≤ c) :
    eLpNorm ((ball (0:X) (2/k)).indicator (fun _ => c)) 1 𝓥 ≤
      ENNReal.ofReal (c*(2/k)) * volume (ball (0:X) 1) := by
  have hf : Module.finrank ℝ X = 1 := by simp [Source]
  apply (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
  rw [eLpNorm_indicator_const measurableSet_ball.nullMeasurableSet one_ne_zero ENNReal.one_ne_top,
    ENNReal.toReal_one,div_one,ENNReal.rpow_one,Measure.addHaar_ball_of_pos _ _ (by positivity),
    hf,pow_one,Real.enorm_of_nonneg hc,ENNReal.ofReal_mul hc,mul_assoc]

private theorem cone_grad {k : ℝ} (hk : 0 < k) :
    ∃ b, IsLeastSobolevBound interval 1 (dlsConeTent 0 k) b ∧
      eLpNorm (dlsGradientSize b) 1 𝓥 ≤ ENNReal.ofReal 2 * volume (ball (0:X) 1) := by
  let : IsFiniteMeasure (𝓥) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hl := dlsConeTent_lipschitz (0:X) hk
  have hf := (memMetricSobolev_of_lipschitz interval interval.isOpen isBounded_ball
    (K := k.toNNReal) (u := dlsConeTent 0 k) hl.dist_le_mul 1 le_rfl).1
  obtain ⟨b,hb⟩ := hf.exists_least_bound interval.isOpen isBounded_ball
  refine ⟨b,hb,?_⟩
  have hu := hb.le_local_lipschitz isBounded_ball hl
    ((memLp_const k).indicator measurableSet_ball.nullMeasurableSet)
    (.of_forall (dlsConeTent_local 0 hk)) 0
  have he : dlsGradientSize b = fun x => |b 0 x| := by
    funext x
    simp [dlsGradientSize,Real.sqrt_sq_eq_abs]
  have hh := cone_bound hk hk.le
  rw [show k * (2/k) = 2 by field_simp] at hh
  rw [he]
  refine (eLpNorm_mono_ae (hb.1.1 0).1.aestronglyMeasurable.norm ?_).trans hh
  filter_upwards [hu,(hb.1.1 0).2] with x hx hy
  simp only [Real.norm_eq_abs,abs_of_nonneg hy]
  exact hx.trans (le_abs_self _)

private theorem cone_distance {k : ℝ} (hk : 0 < k) :
    eLpNorm (fun x => matchingDist (dlsConeTent 0 k x) (zeroMap x)) 1 𝓥 ≤
      ENNReal.ofReal (2/k) * volume (ball (0:X) 1) := by
  have hm : Continuous (fun x : X => matchingDist (dlsConeTent 0 k x) (zeroMap x)) :=
    (dlsConeTent_lipschitz 0 hk).continuous.dist continuous_const
  have hh := cone_bound hk zero_le_one
  rw [one_mul] at hh
  refine (eLpNorm_mono_ae hm.aestronglyMeasurable ?_).trans hh
  filter_upwards with x
  rw [dlsConeTent,zeroMap,matchingDist_one_replicate,dist_zero_right,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_abs,abs_of_nonneg (le_max_right _ _)]
  by_cases hx : x ∈ ball (0:X) (2/k)
  · rw [indicator_of_mem hx,norm_one]
    exact max_le (sub_le_self _ (mul_nonneg hk.le dist_nonneg)) zero_le_one
  rw [indicator_of_notMem hx,norm_zero]
  have hx' := (div_le_iff₀ hk).mp (le_of_not_gt (mt mem_ball.mpr hx))
  exact max_le (by linarith) le_rfl


private theorem cone_values {k : ℝ} (hk : 1 ≤ k) :
    (dlsConeTent 0 k : X → Y) =ᵐ[dlsBoundaryMeasure interval] dlsConeTent 0 1 := by
  filter_upwards [dls_ae_frontier interval] with x hx
  have he : ‖x - center‖ = 1 := by
    rw [← dist_eq_norm]
    exact mem_sphere.mp (frontier_ball_subset_sphere hx)
  have hn (y : X) : ‖y‖ = |y 0| := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
  rw [hn,PiLp.sub_apply,show center 0 = 1 by simp [center]] at he
  rw [dlsConeTent,dlsConeTent,dist_zero_right,hn]
  rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp he with h|h
  · rw [show x 0 = 2 by linarith,abs_of_pos (by norm_num : (0:ℝ) < 2),
      max_eq_right (by linarith : 1 - k * 2 ≤ 0)]
    norm_num
  simp [show x 0 = 0 by linarith]

private theorem continuous_trace {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : X → Y} {K : ℝ≥0}
    (hl : LipschitzWith K f) : MemMetricSobolev interval p f ∧ HasSobolevTraceAt interval p f f := by
  have hf := (memMetricSobolev_of_lipschitz interval interval.isOpen isBounded_ball
    (K := K) (u := f) hl.dist_le_mul p Fact.out).1
  obtain ⟨a,ha,_⟩ := dom.trace_exists_at isBounded_ball hf
  refine ⟨hf,ha.congr_boundary (boundary_ae_eq_iff_probes.mpr (fun T => ?_))⟩
  exact (ha.2.2 T).unique (hasBallAverageTrace_of_continuousOn (dls_ae_frontier interval)
    (hl.continuous.dist continuous_const).continuousOn)

private theorem wrong_trace {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ¬ HasSobolevTraceAt interval p zeroMap (dlsConeTent 0 1) := by
  intro ht
  have he := ht.unique (continuous_trace (p := p) (LipschitzWith.const (Sym.replicate 1 (0:ℝ)))).2
  have h0 : (0:X) ∈ frontier (interval : Set X) := by
    change (0:X) ∈ frontier (ball center 1)
    rw [frontier_ball _ one_ne_zero]
    simp [center]
  have hν : dlsBoundaryMeasure interval {(0:X)} = 1 := by
    rw [dlsBoundaryMeasure,Measure.restrict_apply (measurableSet_singleton _),
      inter_eq_left.mpr (singleton_subset_iff.mpr h0)]
    norm_num [Measure.hausdorffMeasure_zero_singleton]
  have hsub : {(0:X)} ⊆ {x | ¬ dlsConeTent 0 1 x = zeroMap x} := by
    refine singleton_subset_iff.mpr ?_
    change ¬ dlsConeTent (0:X) 1 0 = zeroMap 0
    intro heq
    have hd := congrArg (fun y => matchingDist y (zeroMap 0)) heq
    simp [zeroMap,dlsConeTent,matchingDist_one_replicate] at hd
  have := measure_mono (μ := dlsBoundaryMeasure interval) hsub
  change dlsConeTent 0 1 =ᵐ[dlsBoundaryMeasure interval] zeroMap at he
  rw [hν,ae_iff.mp he] at this
  exact one_ne_zero (le_antisymm this bot_le)


/-- At the endpoint p = 1 the sequential closure assertions fail for
both the matching-exponent and printed exponent-two interpretations. -/
theorem dls_weak_trace_counterexample :
    ∃ (Ω : Opens X) (u : ℕ → X → Y) (f a : X → Y),
      IsBounded (Ω : Set X) ∧ IsConnected (Ω : Set X) ∧ IsDLSLipschitzDomain (n := 0) Ω ∧
      DLSWeakConvergence Ω 1 u f ∧
      (∀ i, HasSobolevTraceAt Ω 1 (u i) a) ∧ ¬ HasSobolevTraceAt Ω 1 f a ∧
      (∀ i, MemMetricSobolev Ω 2 (u i) ∧ HasSobolevTrace Ω (u i) a) ∧
      MemMetricSobolev Ω 2 f ∧ ¬ HasSobolevTrace Ω f a := by
  let u (i : ℕ) := dlsConeTent (0:X) ((i:ℝ)+1)
  have hu (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : ℕ) : MemMetricSobolev interval p (u i) ∧
      HasSobolevTraceAt interval p (u i) (dlsConeTent 0 1) := by
    obtain ⟨hf,ht⟩ := continuous_trace (p := p) (dlsConeTent_lipschitz (0:X)
      (show 0 < (i:ℝ)+1 by positivity))
    exact ⟨hf,ht.congr_boundary (cone_values (by simp))⟩
  have hf (p : ℝ≥0∞) [Fact (1 ≤ p)] : MemMetricSobolev interval p zeroMap :=
    (continuous_trace (p := p) (LipschitzWith.const (Sym.replicate 1 (0:ℝ)))).1
  refine ⟨interval,u,zeroMap,dlsConeTent 0 1,isBounded_ball,
    (convex_ball center 1).isConnected (nonempty_ball.mpr zero_lt_one),dom,?_,
    fun i => (hu 1 i).2,wrong_trace,fun i => hu 2 i,hf 2,wrong_trace (p := 2)⟩
  refine ⟨fun i => (hu 1 i).1,hf 1,?_,?_⟩
  · have h : Tendsto (fun i : ℕ => 2 / ((i:ℝ)+1)) atTop (𝓝 0) := by
      simpa only [mul_zero,mul_one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    have ht := ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal h)
      (Or.inr (measure_ball_ne_top (μ := volume) (x := (0:X)) (r := 1)))
      tendsto_const_nhds (Or.inr ENNReal.ofReal_ne_top)
    rw [ENNReal.ofReal_zero,zero_mul] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) (fun i => cone_distance (show 0 < (i:ℝ)+1 by positivity))
  · let C := ENNReal.ofReal 2 * volume (ball (0:X) 1)
    refine ⟨C.toNNReal,fun i => ?_⟩
    rw [ENNReal.coe_toNNReal (show C ≠ ∞ from
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_ne_top)]
    exact cone_grad (show 0 < (i:ℝ)+1 by positivity)

end LeanGeometry.QValued
