module

public import LeanGeometry.Geometry.Kahler.PrimitivePushforward
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # Real densities for volume pushforwards

A single strictly positive density upstairs with a known pushforward
suffices for absolute continuity of all other pushforwards. Properness
on the open base gives a countable cover by sets of finite measure.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory TopologicalSpace Set Filter
open scoped ENNReal

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {ν : Measure X}

omit [BorelSpace E] in
private theorem sigmaFinite_on_open {B : Opens E} {μ : Measure E}
    (ha : ∀ᵐ y ∂μ, y ∈ B) (hfin : ∀ K : Set E, K ⊆ B → IsCompact K → μ K < ⊤) :
    SigmaFinite μ := by
  have : LocallyCompactSpace (B : Set E) := B.isOpen.locallyCompactSpace
  let K := fun n ↦ Subtype.val '' compactCovering (B : Set E) n
  have hK (n : ℕ) : μ (K n) < ⊤ := hfin _
    (fun _ hx ↦ by obtain ⟨x,_,rfl⟩ := hx; exact x.property)
    ((isCompact_compactCovering (B : Set E) n).image continuous_subtype_val)
  refine ⟨⟨⟨fun n ↦ K n ∪ (B : Set E)ᶜ,fun _ ↦ mem_univ _,?_,?_⟩⟩⟩
  · intro n
    have hzero : μ (B : Set E)ᶜ = 0 := ae_iff.mp ha
    exact (measure_union_le _ _).trans_lt (by rw [hzero,add_zero]; exact hK n)
  · simp only [K,← iUnion_union,← image_iUnion,iUnion_compactCovering,image_univ,
      Subtype.range_coe,union_compl_self]

/-- Obtain a globally measurable real density, integrable on every
compact subset of the base, without any choice of fiber parameters. -/
theorem exists_map_density [IsFiniteMeasureOnCompacts ν] {B : Opens E} {π : X → E}
    (hπ : Measurable π) (hB : ∀ x, π x ∈ B)
    (hproper : ∀ K : Set E, IsCompact K → K ⊆ B → IsCompact (π ⁻¹' K))
    {v : X → ℝ} (hv : Continuous v) (hn : ∀ x, 0 < v x)
    {ρ : Measure E} [SigmaFinite ρ] {c : ℝ}
    (hV : (ν.withDensity (fun x ↦ ENNReal.ofReal (v x))).map π = ENNReal.ofReal c • ρ)
    {u : X → ℝ} (hu : Continuous u) (hu₀ : ∀ x, 0 ≤ u x) :
    ∃ f : E → ℝ, Measurable f ∧ (∀ y, 0 ≤ f y) ∧ LocallyIntegrableOn f B ρ ∧
      (ν.withDensity (fun x ↦ ENNReal.ofReal (u x))).map π =
        ρ.withDensity (fun y ↦ ENNReal.ofReal (f y)) := by
  let μ := (ν.withDensity (fun x ↦ ENNReal.ofReal (u x))).map π
  obtain ⟨ha,hfin,_⟩ := map_density_tests (ν := ν) hπ hB hproper hu hu₀
  have : SigmaFinite μ := sigmaFinite_on_open ha hfin
  have hac : ν ≪ ν.withDensity (fun x ↦ ENNReal.ofReal (v x)) :=
    withDensity_absolutelyContinuous' hv.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (hn x)).ne')
  have hab : μ ≪ ρ := by
    have h := hac.map hπ
    rw [hV] at h
    exact ((withDensity_absolutelyContinuous _ _).map hπ).trans
      (h.trans Measure.smul_absolutelyContinuous)
  let f := fun y ↦ (μ.rnDeriv ρ y).toReal
  have hf : Measurable f := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have he : μ = ρ.withDensity (fun y ↦ ENNReal.ofReal (f y)) := by
    refine (Measure.withDensity_rnDeriv_eq _ _ hab).symm.trans (withDensity_congr_ae ?_)
    filter_upwards [Measure.rnDeriv_lt_top μ ρ] with y hy
    exact (ENNReal.ofReal_toReal hy.ne).symm
  refine ⟨f,hf,fun _ ↦ ENNReal.toReal_nonneg,?_,he⟩
  refine (locallyIntegrableOn_iff B.isOpen.isLocallyClosed).mpr fun K hk hc ↦ ?_
  refine ⟨hf.aestronglyMeasurable,?_⟩
  have h : μ K < ⊤ := hfin K hk hc
  rw [he,withDensity_apply _ hc.measurableSet] at h
  simpa only [HasFiniteIntegral,Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,f] using h

end LeanGeometry.Kahler
