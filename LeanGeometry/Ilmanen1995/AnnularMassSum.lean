module

public import LeanGeometry.Ilmanen1995.BlowupChartAtlasOverlap
public import LeanGeometry.Ilmanen1995.SlicewiseIntegralBlowup
import Mathlib.Data.Set.Card.Arithmetic

/-! # Splitting the regular shrinker mass over disjoint end domains

Ilmanen (1995), Theorem 1, steps 3–4, p. 25. The regular atlas counts
the sheets away from the exceptional values. A finite disjoint decomposition
of the preimage of a punctured ball splits this mass, even when the images
of the domains overlap.
-/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory Set
open scoped ENNReal

/-- A finite partition of a preimage splits the measure weighted by fiber
cardinality into the sum of the individual weights. -/
public theorem sum_withDensity_card_restrict {Y E : Type*} [MeasurableSpace E]
    (f : Y → E) (μ : Measure E) {n : ℕ} (U : Fin n → Set Y) {V : Set E}
    (hV : MeasurableSet V) (hPair : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (hcover : f ⁻¹' V = ⋃ i, U i) (hfin : ∀ z, (f ⁻¹' {z}).Finite)
    (hm : ∀ i, Measurable (fun z ↦ (Nat.card ↥(U i ∩ f ⁻¹' {z}) : ℝ≥0∞))) :
    (μ.withDensity (fun z ↦ (Nat.card (f ⁻¹' {z}) : ℝ≥0∞))).restrict V =
      ∑ i, μ.withDensity (fun z ↦ (Nat.card ↥(U i ∩ f ⁻¹' {z}) : ℝ≥0∞)) := by
  let w (i : Fin n) (z : E) := (Nat.card ↥(U i ∩ f ⁻¹' {z}) : ℝ≥0∞)
  have hsum : V.indicator (fun z ↦ (Nat.card (f ⁻¹' {z}) : ℝ≥0∞)) =
      fun z ↦ ∑ i, w i z := by
    funext z
    have hc := ncard_iUnion_of_finite (s := fun i ↦ U i ∩ f ⁻¹' {z})
      (fun _ ↦ (hfin z).subset inter_subset_right)
      (fun _ _ hij ↦ (hPair hij).mono inter_subset_left inter_subset_left)
    rw [← iUnion_inter, ← hcover, ← preimage_inter, finsum_eq_sum_of_fintype] at hc
    simp only [w, Nat.card_coe_set_eq, ← Nat.cast_sum, ← hc]
    by_cases hz : z ∈ V
    · rw [indicator_of_mem hz, inter_singleton_of_mem hz]
    · rw [indicator_of_notMem hz, inter_singleton_of_notMem hz]
      simp
  rw [restrict_withDensity hV, ← withDensity_indicator hV, hsum, ← Measure.sum_fintype]
  ext A hA
  rw [withDensity_apply _ hA, lintegral_finsetSum _ (f := w) (fun i _ ↦ hm i),
    Measure.sum_apply _ hA, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ (withDensity_apply (w i) hA).symm

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν m : ℝ → Measure E} {Q A : Set E} {θ : E → ℝ} {y : E} {T d : ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}

/-- The immersion of the regular atlas already accounts for the entire
time-`-1` measure, since the omitted exceptional values have zero area. -/
public theorem UnconditionalShrinkerAtlasData.mass_eq_withDensity_card_fiber
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d) (hQ : IsDiscrete Q) :
    ν (-1) = (μHE[2] : Measure E).withDensity
      (fun z ↦ (Nat.card (D.atlas.immersion ⁻¹' {z}) : ℝ≥0∞)) := by
  obtain ⟨_, _, _, hm, hg, _⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, hA, _, _, _, _, hmass, _⟩ := hg
  rw [hA, hm, ← withDensity_indicator Measure.isClosed_support.measurableSet] at hmass
  have hnull : (μHE[2] : Measure E) Q = 0 := by
    have hcnt : Q.Countable := IsLindelof.of_coe.countable_of_isDiscrete hQ
    let _ := Measure.nullSingletonClass_hausdorff E (show 0 < ((2 : ℕ) : ℝ) by norm_num)
    rw [Measure.euclideanHausdorffMeasure_def, smul_apply, hcnt.measure_zero, smul_zero]
  refine hmass.trans (withDensity_congr_ae ?_)
  filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
  by_cases hmem : z ∈ (ν (-1)).support
  · have hreg : z ∈ (ν (-1)).support \ Q := ⟨hmem, hz⟩
    have hc := D.atlas.fiber_multiplicity_eq_density (D.fiber_finite z hreg) (D.fiber_mult z hreg)
    rw [indicator_of_mem hmem, ← hc.2, ENNReal.ofReal_natCast]
  · have he : D.atlas.immersion ⁻¹' {z} = ∅ := preimage_singleton_eq_empty.mpr
      (by rw [D.range_eq]; exact fun h ↦ hmem h.1)
    rw [indicator_of_notMem hmem, he]
    simp

end LeanGeometry.Ilmanen1995
