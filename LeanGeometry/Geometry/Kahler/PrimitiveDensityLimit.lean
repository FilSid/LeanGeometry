module

public import LeanGeometry.Geometry.Kahler.PrimitiveRadon
public import LeanGeometry.Geometry.Kahler.PrimitiveVolumeError

/-! # Real L¹ limits for normalized volume pushforwards

A continuous positive vertical weight and the upper volume error
bound on each compact set suffice. The limiting base factor may
be measurable only up to null sets. Its representative agrees on
the total space almost everywhere by absolute continuity.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory TopologicalSpace Set Filter
open scoped ENNReal Topology

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {ν : Measure X}

/-- Produce real densities of continuous volume weights and prove
local L¹ convergence using only the first mass of the trace error. -/
theorem exists_density_limit_of_vertical_error [IsFiniteMeasureOnCompacts ν]
    {B : Opens E} {π : X → E} (hπ : Measurable π) (hB : ∀ x, π x ∈ B)
    (hproper : ∀ K : Set E, IsCompact K → K ⊆ B → IsCompact (π ⁻¹' K))
    {μ : Measure E} [SigmaFinite μ] {ι : Type*} {l : Filter ι}
    {v u m : ι → X → ℝ} {g : E → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hv : ∀ j, Continuous (v j)) (hn : ∀ j x, 0 < v j x)
    (hu : ∀ j, Continuous (u j)) (hu₀ : ∀ j x, 0 ≤ u j x)
    (hg : AEMeasurable g μ) (hg₀ : ∀ᵐ y ∂μ, 0 ≤ g y)
    (hV : ∀ j, (ν.withDensity (fun x ↦ ENNReal.ofReal (v j x))).map π = ENNReal.ofReal c • μ)
    (hbound : ∀ K : Set E, IsCompact K → K ⊆ B →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ j, ∀ᵐ x ∂ν, π x ∈ K →
        0 ≤ u j x - v j x * g (π x) ∧ u j x - v j x * g (π x) ≤ L * m j x)
    (hmass : ∀ K : Set E, IsCompact K → K ⊆ B →
      Tendsto (fun j ↦ ∫⁻ x in π ⁻¹' K, ENNReal.ofReal (m j x) ∂ν) l (𝓝 0)) :
    ∃ f : ι → E → ℝ,
      (∀ j, Measurable (f j) ∧ (∀ y, 0 ≤ f j y) ∧ LocallyIntegrableOn (f j) B μ ∧
        (ν.withDensity (fun x ↦ ENNReal.ofReal (u j x))).map π =
          μ.withDensity (fun y ↦ ENNReal.ofReal (f j y))) ∧
      (∀ j, ∀ᵐ y ∂μ, c * g y ≤ f j y) ∧
      ∀ K : Set E, IsCompact K → K ⊆ B →
        Tendsto (fun j ↦ eLpNorm (f j - (fun y ↦ c * g y)) 1 (μ.restrict K)) l (𝓝 0) := by
  choose f hf using fun j ↦ exists_map_density hπ hB hproper (hv j) (hn j) (hV j) (hu j) (hu₀ j)
  refine ⟨f,hf,?_⟩
  cases isEmpty_or_nonempty ι with
  | inl h =>
    exact ⟨fun j ↦ isEmptyElim j,fun _ _ _ ↦ tendsto_of_isEmpty⟩
  | inr h =>
    obtain ⟨j₀⟩ := h
    have hac : ν.map π ≪ μ := by
      have h := (withDensity_absolutelyContinuous' (μ := ν) (hv j₀).aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (hn j₀ x)).ne')).map hπ
      rw [hV] at h
      exact h.trans Measure.smul_absolutelyContinuous
    let a := hg.mk g
    have he : g =ᵐ[μ] a := hg.ae_eq_mk
    have hep : ∀ᵐ x ∂ν, g (π x) = a (π x) :=
      ae_of_ae_map hπ.aemeasurable (hac.ae_eq he)
    have ha : ∀ᵐ y ∂μ, 0 ≤ a y := (hg₀.and he).mono fun _ h ↦ h.2 ▸ h.1
    have hap : ∀ᵐ x ∂ν, 0 ≤ a (π x) := ae_of_ae_map hπ.aemeasurable (ha.filter_mono hac.ae_le)
    have hle (j : ι) : ∀ᵐ x ∂ν, v j x * a (π x) ≤ u j x := by
      have : LocallyCompactSpace (B : Set E) := B.isOpen.locallyCompactSpace
      let K := fun n ↦ Subtype.val '' compactCovering (B : Set E) n
      have hk (n : ℕ) : ∀ᵐ x ∂ν, π x ∈ K n → v j x * g (π x) ≤ u j x := by
        obtain ⟨_,_,h⟩ := hbound (K n)
          ((isCompact_compactCovering (B : Set E) n).image continuous_subtype_val)
          (fun _ hx ↦ by obtain ⟨x,_,rfl⟩ := hx; exact x.property)
        exact (h j).mono fun _ hx h₁ ↦ sub_nonneg.mp (hx h₁).1
      filter_upwards [ae_all_iff.mpr hk,hep] with x hx he'
      obtain ⟨n,hn'⟩ := exists_mem_compactCovering (⟨π x,hB x⟩ : (B : Set E))
      rw [← he']
      exact hx n ⟨_,hn',rfl⟩
    have hres (K : Set E) (hK : IsCompact K) (hKB : K ⊆ B) :
        (∀ j, ∀ᵐ y ∂μ, c * g y ≤ f j y) ∧
        Tendsto (fun j ↦ eLpNorm (f j - (fun y ↦ c * g y)) 1 (μ.restrict K)) l (𝓝 0) := by
      obtain ⟨L,hL,hb⟩ := hbound K hK hKB
      have hb' (j : ι) : ∀ᵐ x ∂ν, π x ∈ K → u j x - v j x * a (π x) ≤ L * m j x := by
        filter_upwards [hb j,hep] with x hx he' hk
        rw [← he']
        exact (hx hk).2
      obtain ⟨hl,ht⟩ := tendsto_eLpNorm_of_vertical_error hπ hK.measurableSet hc hL
        (fun j ↦ (hv j).measurable) (fun j x ↦ (hn j x).le) hg.measurable_mk ha hap
        (fun j ↦ (hf j).1) (fun j ↦ (hf j).2.1) hV (fun j ↦ (hf j).2.2.2) hle hb'
        (hmass K hK hKB)
      refine ⟨fun j ↦ ?_,ht.congr' (Eventually.of_forall fun j ↦ ?_)⟩
      · filter_upwards [hl j,he] with y hy he'
        exact he' ▸ hy
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_of_ae he] with y hy
      exact congrArg (fun z ↦ f j y - c * z) hy.symm
    exact ⟨(hres ∅ isCompact_empty (empty_subset _)).1,fun K hK hKB ↦ (hres K hK hKB).2⟩

end LeanGeometry.Kahler
