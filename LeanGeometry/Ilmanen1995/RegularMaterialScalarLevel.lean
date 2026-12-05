module

public import LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
public import LeanGeometry.Ilmanen1995.CoareaDensity

/-! # Regular material scalar levels and their induced arclength -/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Set
open scoped ContDiff

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A regular scalar level equipped with the induced, sheet-counting
arclength. The product charts identify the arclength locally. -/
public structure RegularMaterialScalarLevel (S : ProperImmersedSurfaceSlice M E)
    (f : M → ℝ) where
  value : ℝ
  charts : ℕ → OpenPartialHomeomorph M Plane
  inverse : ℕ → Plane → M
  arclength : Measure M
  regular_cover : (⋃ i, (charts i).source) =
    {x : M | ∃ i, x ∈ (S.charts i).source ∧ fderiv ℝ (f ∘ S.inverse i) (S.charts i x) ≠ 0}
  product_charts : ∀ i, Measurable (inverse i) ∧ EqOn (inverse i) (charts i).symm (charts i).target ∧
    EqOn (Prod.fst ∘ charts i) f (charts i).source
  position_smooth : ∀ i, ContDiffOn ℝ 1 (S.position ∘ inverse i) (charts i).target
  transitions : ∀ i j, ContDiffOn ℝ 1 ((charts i).symm.trans (charts j))
    ((charts i).symm.trans (charts j)).source
  immersion : ∀ i z, z ∈ (charts i).target →
    LinearIndependent ℝ (fun l : Fin 2 ↦ fderiv ℝ (S.position ∘ inverse i) z (frame l))
  arclength_chart : ∀ i, arclength.restrict (charts i).source =
    (volume.withDensity
      (fun s ↦ coareaSliceDensity (S.position ∘ inverse i) (charts i).target (value, s))).map
        (fun s ↦ inverse i (value, s))
  full_regular_level : f ⁻¹' {value} ⊆ ⋃ i, (charts i).source
  on_level : arclength.restrict (f ⁻¹' {value}) = arclength

end LeanGeometry.Ilmanen1995
