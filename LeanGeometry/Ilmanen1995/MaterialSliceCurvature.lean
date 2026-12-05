module

public import LeanGeometry.Ilmanen1995.MaterialCurvatureField
public import LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FinCases

/-! # Squared second fundamental form on a material slice -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "basis" => Module.Basis.finTwoProd ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual square of the second fundamental form in material coordinates.
Compatibility of the chart transitions makes this independent of the
covering chart used to compute it. -/
@[expose] public noncomputable def secondFundamentalSq (S : ProperImmersedSurfaceSlice M E)
    (x : M) : ℝ :=
  chartSecondFundamentalSq (S.position ∘ S.inverse (S.cover x).choose) basis
    (S.charts (S.cover x).choose x)

private theorem secondFundamentalSq_spec (S : ProperImmersedSurfaceSlice M E) :
    Continuous S.secondFundamentalSq ∧ (∀ x, 0 ≤ S.secondFundamentalSq x) ∧
      ∀ i x, x ∈ (S.charts i).source → S.secondFundamentalSq x =
        chartSecondFundamentalSq (S.position ∘ S.inverse i) basis (S.charts i x) := by
  have hCover : (⋃ j, (S.charts j).source) = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr (S.cover x)
  have hSmooth : ∀ i, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ S.position (S.inverse i z.2))
      (univ ×ˢ (S.charts i).target) := by
    intro i
    exact (S.smooth i).comp contDiffOn_snd (fun _ hz ↦ hz.2)
  have hImm : ∀ i (s : ℝ) z, s ∈ univ → z ∈ (S.charts i).target →
      Injective (fderiv ℝ (S.position ∘ S.inverse i) z) := by
    intro i s z _ hz
    have hb : (frame : Fin 2 → Plane) = ⇑basis := by
      funext j
      fin_cases j <;> simp
    exact LinearMap.injective_of_linearIndependent (f := (fderiv ℝ (S.position ∘ S.inverse i) z).toLinearMap)
      (by rw [hb, (Module.Basis.finTwoProd ℝ).span_eq]) (S.frameIndependent i z hz)
  obtain ⟨A, hContinuous, hNonneg, hChart⟩ :=
    exists_continuousOn_material_secondFundamentalSq (I := (univ : Set ℝ)) isOpen_univ S.charts
      hCover S.transitions S.inverse S.inverse_eq (fun z ↦ S.position z.2) hSmooth hImm
  have hLocal (i : ℕ) (x : M) (hx : x ∈ (S.charts i).source) :
      A (0, x) = chartSecondFundamentalSq (S.position ∘ S.inverse i) basis (S.charts i x) := by
    have hz := (S.charts i).map_source hx
    have h := hChart i 0 (S.charts i x) (mem_univ _) hz
    rwa [S.inverse_eq i hz, (S.charts i).left_inv hx] at h
  have hEq : (fun x ↦ A (0, x)) = S.secondFundamentalSq :=
    funext fun x ↦ hLocal (S.cover x).choose x (S.cover x).choose_spec
  have hC : Continuous A := continuousOn_univ.mp (by simpa only [univ_prod_univ] using hContinuous)
  refine ⟨hEq ▸ hC.comp (continuous_const.prodMk continuous_id), ?_, ?_⟩
  · rw [← hEq]
    exact fun x ↦ hNonneg (0, x) ⟨mem_univ _, mem_univ _⟩
  · rw [← hEq]
    exact hLocal

/-- The actual material second fundamental form square is continuous. -/
public theorem continuous_secondFundamentalSq (S : ProperImmersedSurfaceSlice M E) :
    Continuous S.secondFundamentalSq := S.secondFundamentalSq_spec.1

/-- The actual material second fundamental form square is nonnegative. -/
public theorem secondFundamentalSq_nonneg (S : ProperImmersedSurfaceSlice M E) (x : M) :
    0 ≤ S.secondFundamentalSq x := S.secondFundamentalSq_spec.2.1 x

/-- The actual material second fundamental form square is the same in
every covering chart. -/
public theorem secondFundamentalSq_eq_chart (S : ProperImmersedSurfaceSlice M E)
    {i : ℕ} {x : M} (hx : x ∈ (S.charts i).source) :
    S.secondFundamentalSq x = chartSecondFundamentalSq (S.position ∘ S.inverse i) basis
      (S.charts i x) :=
  S.secondFundamentalSq_spec.2.2 i x hx

variable [MeasurableSpace E] [OpensMeasurableSpace M] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
private theorem integrableOn_continuous_of_subset_isCompact (S : ProperImmersedSurfaceSlice M E)
    {f : M → ℝ} (hf : Continuous f) {B K : Set E} (hBK : B ⊆ K) (hK : IsCompact K) :
    IntegrableOn f (S.position ⁻¹' B) S.area := by
  let : IsFiniteMeasureOnCompacts S.area := S.area_compact_finite
  exact (hf.continuousOn.integrableOn_compact' (S.proper.isCompact_preimage hK)
    (S.proper.continuous.measurable hK.measurableSet)).mono_set (preimage_mono hBK)

/-- On a measurable subset of a compact ambient set, the actual
curvature square is integrable with the material area measure. -/
public theorem integrableOn_secondFundamentalSq_of_subset_isCompact (S : ProperImmersedSurfaceSlice M E)
    {B K : Set E} (hBK : B ⊆ K) (hK : IsCompact K) :
    IntegrableOn S.secondFundamentalSq (S.position ⁻¹' B) S.area :=
  S.integrableOn_continuous_of_subset_isCompact S.continuous_secondFundamentalSq hBK hK

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
