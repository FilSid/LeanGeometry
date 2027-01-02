module

public import LeanGeometry.Ilmanen1995.FlatPlaneFlow
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Real.ENatENNReal
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Real.Cardinality
import LeanGeometry.Ilmanen1995.GaussianAreaDensity
public import LeanGeometry.Ilmanen1995.GaussianBlowupDensity

/-! # The two literal readings of Theorem 1(ii)–(iii), Ilmanen (1995), p. 21

A stationary plane has the same mass at every positive zoom. Its normalized
area density is one, whereas its shrinking-ball mass tends to zero. No
surjection onto the support can satisfy (ii) with this latter limit.
The time domain in (3) also prevents any selection tending to positive one.
-/

noncomputable section
namespace LeanGeometry.Ilmanen1995.StationaryPlane

open MeasureTheory Set Function Filter Metric
open scoped Manifold ContDiff ENNReal Topology
local notation "P" => ℝ × ℝ
local notation "E" => EuclideanSpace ℝ (Fin 3)

public theorem finite_compacts : IsFiniteMeasureOnCompacts mass := by
  constructor
  intro K hK
  rw [mass, Measure.map_apply inclusion.continuous.measurable hK.measurableSet]
  exact ((isProperMap_iff_isCompact_preimage.mp proper).2 hK).measure_lt_top

public theorem regular : mass.Regular := by
  let _ := finite_compacts
  infer_instance

public theorem dilate {a : ℝ} (ha : 0 < a) : dilateAreaMeasure a mass = mass := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure P) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hE : Measurable (fun z : E ↦ a • z) := by fun_prop
  have hP : Measurable (fun p : P ↦ a • p) := by fun_prop
  have hc : (fun z : E ↦ a • z) ∘ inclusion = inclusion ∘ (fun p : P ↦ a • p) :=
    funext fun p ↦ (map_smul inclusion a p).symm
  rw [dilateAreaMeasure, mass, Measure.map_map hE inclusion.continuous.measurable, hc,
    ← Measure.map_map inclusion.continuous.measurable hP, Measure.map_addHaar_smul _ ha.ne',
    Measure.map_smul _ inclusion.continuous.measurable.aemeasurable, smul_smul,
    ← ENNReal.ofReal_mul (sq_nonneg _), show Module.finrank ℝ P = 2 by simp,
    abs_of_pos (by positivity : 0 < (a ^ 2)⁻¹), mul_inv_cancel₀ (by positivity),
    ENNReal.ofReal_one, one_smul]

@[expose] public def slices (u : ℝ) : Measure E :=
  (smoothFlowArea flow smooth u).map (fun p ↦ flow (u,p))

public theorem zoom {a t : ℝ} (ha : 0 < a) (ht : 1 + a^2 * t ∈ Ico (0:ℝ) 1) :
    parabolicAreaFlowRescale 0 1 a slices t = mass := by
  rw [parabolicAreaFlowRescale, slices, area ht, parabolicAreaRescale_zero]
  exact dilate (inv_pos.mpr ha)

public theorem convergence {k : ℕ → ℝ} (hp : ∀ n, 0 < k n)
    (hz : Tendsto k atTop (𝓝 0)) {t : ℝ} (ht : t < 0) :
    (∀ᶠ n in atTop, 1 + k n ^ 2 * t ∈ Ico (0:ℝ) 1) ∧
    VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale 0 1 (k n) slices t) atTop mass := by
  have he : ∀ᶠ n in atTop, 1 + k n ^ 2 * t ∈ Ico (0:ℝ) 1 := by
    filter_upwards [eventually_parabolicTime_mem_Ioo (s := 1) hp hz ht zero_lt_one] with n hn
    rw [sub_self] at hn
    exact Ioo_subset_Ico_self hn
  refine ⟨he, fun f _ _ ↦ tendsto_const_nhds.congr' ?_⟩
  filter_upwards [he] with n hn
  rw [zoom (hp n) hn]

public theorem blowup : IsWeakAreaBlowupAt (Ico 0 1) slices 0 1 (fun _ ↦ mass) := by
  let k (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hp : ∀ n, 0 < k n := fun n ↦ by unfold k; positivity
  have hz : Tendsto k atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨k, hp, hz, fun _ ht ↦ ⟨regular, finite_compacts, convergence hp hz ht⟩⟩

public theorem mem_support (p : P) : inclusion p ∈ mass.support := by
  refine (Measure.mem_support_iff_forall _).mpr fun U hU ↦ ?_
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hU
  apply lt_of_lt_of_le _ (measure_mono hs)
  rw [ball_mass p hr, ENNReal.ofReal_pos]
  positivity

public theorem normalized_density (p : P) :
    Tendsto (fun r ↦ mass.real (ball (inclusion p) r) / (Real.pi * r^2))
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h : 0 < Real.pi * r^2 := mul_pos Real.pi_pos (pow_pos (mem_Ioi.mp hr) _)
  rw [Measure.real, ball_mass p hr, ENNReal.toReal_ofReal h.le, div_self h.ne']

/-- The terminal Gaussian density is also one. All negative-time limit slices
share this same centered Gaussian mass. -/
public theorem gaussian_density : HasGaussianBlowupDensity slices 0 1 (fun _ ↦ mass) 1 := by
  have ht : (0:ℝ) ∈ Ico 0 1 := by norm_num
  have hinit (z : E) (r : ℝ) (hr : 0 < r) :
      smoothFlowArea flow smooth 0 ((fun x ↦ flow (0,x)) ⁻¹' ball z r)
        ≤ ENNReal.ofReal (1 * Real.pi * r^2) :=
    ((smoothFlowArea_eq_lintegral_fiber_card flow smooth ht immersion proper).2.2 _
      measurableSet_ball).trans_le (initial_bound z r hr)
  obtain ⟨_,d,hd,h⟩ := IsWeakAreaBlowupAt.gaussian_density_of_slicewise_proper_flow
    flow smooth (fun _ _ ↦ immersion) (fun _ _ ↦ proper) (fun s _ ↦ stationary s) 0
    zero_le_one hinit zero_lt_one (ν := fun _ ↦ mass) blowup
  have hlim := tendsto_surfaceGaussianMass_of_area_density mass (inclusion 0) (-1)
    Real.pi_pos.le (fun _ hr ↦ (ball_mass 0 hr).le) (normalized_density 0)
  rw [map_zero] at hlim
  have hle : 1 ≤ d := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ((h.2 (-1) (by norm_num)).2 0 _ (lt_add_of_pos_right _ (pow_pos (mem_Ioi.mp hr) 2))).2
  rw [le_antisymm hd.2 hle] at h
  exact h

public theorem raw_mass_limit (p : P) :
    Tendsto (fun r ↦ mass (ball (inclusion p) r)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : Tendsto (fun r : ℝ ↦ Real.pi * r^2) (𝓝[>] 0) (𝓝 0) := by
    have hr : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hr.pow 2).const_mul Real.pi
  apply (show Tendsto (fun r ↦ ENNReal.ofReal (Real.pi * r^2)) (𝓝[>] (0:ℝ)) (𝓝 0) by
    simpa using ENNReal.tendsto_ofReal h).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr using (ball_mass p hr).symm

/-- Even without properness or smoothness, no surjection can realize the
unnormalized mass as a fiber count outside a discrete exceptional set.
The extended cardinality also rules out infinite fibers. -/
public theorem not_raw_multiplicity (Q : Set E) (hQ : IsDiscrete Q)
    {X : Type*} (f : X → E) (hf : mass.support ⊆ range f) :
    ¬ ∀ z ∈ mass.support \ Q,
      Tendsto (fun r ↦ mass (ball z r)) (𝓝[>] (0:ℝ)) (𝓝 ((f ⁻¹' {z}).encard : ℝ≥0∞)) := by
  intro h
  have hcnt : Q.Countable := IsLindelof.of_coe.countable_of_isDiscrete hQ
  apply not_countable_univ (α := P)
  refine (hcnt.preimage injective).mono ?_
  intro p _
  by_contra hn
  obtain ⟨x,hx⟩ := hf (mem_support p)
  have he := tendsto_nhds_unique (h _ ⟨mem_support p,hn⟩) (raw_mass_limit p)
  exact encard_ne_zero_of_mem (s := f ⁻¹' {inclusion p}) (a := x) hx (ENat.toENNReal_eq_zero.mp he)

/-- The domain in (3) forbids the printed time limit for every subsequence,
even if admissibility is imposed only eventually. -/
public theorem not_positive_time (T : ℝ) (k : ℕ → ℝ) :
    ¬ ∃ (j : ℕ → ℕ) (t : ℕ → ℝ), Tendsto t atTop (𝓝 1) ∧
      (∀ᶠ n in atTop, t n ∈ Ico (-T / k (j n)^2) 0) := by
  rintro ⟨j,t,ht,hdom⟩
  obtain ⟨n,hpos,hn⟩ := ((ht.eventually (lt_mem_nhds zero_lt_one)).and hdom).exists
  exact hn.2.not_ge hpos.le

end LeanGeometry.Ilmanen1995.StationaryPlane
