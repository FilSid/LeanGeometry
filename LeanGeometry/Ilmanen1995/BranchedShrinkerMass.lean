module

public import LeanGeometry.Ilmanen1995.Theorem1BranchedShrinker
import LeanGeometry.Ilmanen1995.DilatedApproximateTangent

/-! # Counting the sheets of a branched shrinker at negative times

Ilmanen (1995), Theorem 1(ii), pp. 20–21. The exceptional values have zero
Hausdorff area. Dilation transports the entire weight, including the zero
extension of the multiplicity off the support.
-/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem fiber_smul_eq {a : ℝ} (ha : 0 < a) (f : X → E) (z : E) :
    (fun x ↦ a • f x) ⁻¹' {z} = f ⁻¹' {a⁻¹ • z} :=
  Set.ext fun _ ↦ (eq_inv_smul_iff₀ ha.ne').symm

variable [MeasurableSpace E] [BorelSpace E]

private theorem dilateAreaMeasure_withDensity_card_fiber {a : ℝ} (ha : 0 < a) (f : X → E) :
    dilateAreaMeasure a ((μHE[2] : Measure E).withDensity
        (fun z ↦ (Nat.card (f ⁻¹' {z}) : ℝ≥0∞))) =
      (μHE[2] : Measure E).withDensity
        (fun z ↦ (Nat.card ((fun x ↦ a • f x) ⁻¹' {z}) : ℝ≥0∞)) := by
  let e : E ≃ₜ E := Homeomorph.smulOfNeZero a ha.ne'
  have harea : dilateAreaMeasure a (μHE[2] : Measure E) = μHE[2] := by
    have h := dilateAreaMeasure_restrict_area ha (MeasurableSet.univ (α := E))
    rw [Measure.restrict_univ, show (fun x ↦ a • x) '' (univ : Set E) = univ from
      image_univ.trans e.surjective.range_eq, Measure.restrict_univ] at h
    exact h
  conv_rhs => rw [← harea]
  rw [dilateAreaMeasure, dilateAreaMeasure, withDensity_smul_measure]
  congr 1
  ext U hU
  rw [show (fun x : E ↦ a • x) = ⇑e from rfl, Measure.map_apply e.measurable hU,
    withDensity_apply _ (e.measurable hU), withDensity_apply _ hU, e.measurableEmbedding.restrict_map,
    e.measurableEmbedding.lintegral_map]
  simp only [fiber_smul_eq ha, show ∀ z, a⁻¹ • e z = z from fun z ↦ inv_smul_smul₀ ha.ne' z]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [TopologicalSpace X] [ChartedSpace ℂ X] [FiniteDimensional ℝ E]
    {ν m : ℝ → Measure E} {Q A : Set E} {θ : E → ℝ} {G : ℕ} {H : ℕ → M → E}
    {f : X → E} {y : E} {T d : ℝ} {W : Measure (SurfaceVarifoldPoint E)}
    {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}

/-- The whole negative-time measure counts fibers of the dilated parametrization.
The formula also holds on sets meeting the exceptional values. -/
public theorem HasBranchedShrinkerCuts.measure_eq_withDensity_card_fiber
    (hc : HasBranchedShrinkerCuts ν Q θ G H f)
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d) (hQ : IsDiscrete Q)
    {s : ℝ} (hs : s < 0) :
    ν s = (μHE[2] : Measure E).withDensity
      (fun z ↦ (Nat.card ((fun x ↦ Real.sqrt (-s) • f x) ⁻¹' {z}) : ℝ≥0∞)) := by
  obtain ⟨_, _, _, hm, hg, _, _, _, _, _, hscale⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, hA, _, _, _, _, hmass, _⟩ := hg
  rw [hA, hm, ← withDensity_indicator Measure.isClosed_support.measurableSet] at hmass
  have hnull : (μHE[2] : Measure E) Q = 0 := by
    have hcnt : Q.Countable := IsLindelof.of_coe.countable_of_isDiscrete hQ
    let _ := Measure.nullSingletonClass_hausdorff E (show 0 < ((2 : ℕ) : ℝ) by norm_num)
    rw [Measure.euclideanHausdorffMeasure_def, smul_apply, hcnt.measure_zero, smul_zero]
  rw [(hscale s hs).1, ← dilateAreaMeasure_withDensity_card_fiber
    (Real.sqrt_pos.mpr (neg_pos.mpr hs))]
  apply congrArg (dilateAreaMeasure (Real.sqrt (-s)))
  refine hmass.trans (withDensity_congr_ae ?_)
  filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
  by_cases hmem : z ∈ (ν (-1)).support
  · rw [indicator_of_mem hmem, ← hc.multiplicity z ⟨hmem, hz⟩, ENNReal.ofReal_natCast]
  · have he : f ⁻¹' {z} = ∅ := preimage_singleton_eq_empty.mpr
      (by rwa [hc.parametrization.range_eq])
    rw [indicator_of_notMem hmem, he]
    simp

/-- Outside the dilated exceptional set the fiber is finite and its cardinality
equals the normalized area density. Both are zero off the support. -/
public theorem HasBranchedShrinkerCuts.regular_fiber
    (hc : HasBranchedShrinkerCuts ν Q θ G H f)
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    {s : ℝ} (hs : s < 0) (z : E) (hz : (Real.sqrt (-s))⁻¹ • z ∉ Q) :
    ((fun x ↦ Real.sqrt (-s) • f x) ⁻¹' {z}).Finite ∧
      Tendsto (fun r ↦ (ν s).real (ball z r) / (Real.pi * r ^ 2))
        (𝓝[>] 0) (𝓝 (Nat.card ((fun x ↦ Real.sqrt (-s) • f x) ⁻¹' {z}) : ℝ)) := by
  have ha := Real.sqrt_pos.mpr (neg_pos.mpr hs)
  by_cases hmem : z ∈ (ν s).support
  · have hbase : (Real.sqrt (-s))⁻¹ • z ∈ (ν (-1)).support \ Q := by
      refine ⟨?_, hz⟩
      rw [← hc.parametrization.range_eq]
      rw [hc.parametrization.support_eq s hs] at hmem
      obtain ⟨x, rfl⟩ := hmem
      exact ⟨x, (inv_smul_smul₀ ha.ne' _).symm⟩
    rw [fiber_smul_eq ha, hc.multiplicity _ hbase]
    refine ⟨(hc.parametrization.regular_fiber _ hbase).1, ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hscale⟩ := h
    obtain ⟨_, _, hm, _, ht, _⟩ := hscale s hs
    rw [← hm] at hmem ⊢
    exact (ht z hmem).2.1
  · have he : (fun x ↦ Real.sqrt (-s) • f x) ⁻¹' {z} = ∅ :=
      preimage_singleton_eq_empty.mpr (by rwa [← hc.parametrization.support_eq s hs])
    rw [he]
    refine ⟨finite_empty, ?_⟩
    obtain ⟨U, hu, hzero⟩ := Measure.notMem_support_iff_exists.mp hmem
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hu
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with r hr
    simp [Measure.real, measure_mono_null ((ball_subset_ball hr.le).trans hsub) hzero]

end LeanGeometry.Ilmanen1995
