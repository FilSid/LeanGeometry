module

public import LeanGeometry.Ilmanen1995.CoareaDensity
public import LeanGeometry.Ilmanen1995.MaterialMeanCurvature
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Topology.Maps.Proper.Basic

/-! # Proper immersed material slices and their mean curvature -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "planeModel" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A proper immersed slice with its actual chartwise Gram area. The fields
are atlas data and support/regularity conditions for the slice. -/
public structure ProperImmersedSurfaceSlice (M E : Type*) [TopologicalSpace M]
    [ChartedSpace Plane M] [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  charts : ℕ → OpenPartialHomeomorph M Plane
  inverse : ℕ → Plane → M
  cover : ∀ x, ∃ i, x ∈ (charts i).source
  position : M → E
  proper : IsProperMap position
  chartSmooth : ∀ i, ContMDiffOn planeModel planeModel ∞ (charts i).symm (charts i).target
  inverseMeasurable : ∀ i, Measurable (inverse i)
  inverse_eq : ∀ i, EqOn (inverse i) (charts i).symm (charts i).target
  transitions : ∀ i j, ContDiffOn ℝ 2 ((charts i).symm.trans (charts j))
    ((charts i).symm.trans (charts j)).source
  smooth : ∀ i, ContDiffOn ℝ 2 (position ∘ inverse i) (charts i).target
  frameIndependent : ∀ i z, z ∈ (charts i).target →
    LinearIndependent ℝ (fun j ↦ fderiv ℝ (position ∘ inverse i) z (frame j))
  area : Measure M
  area_compact_finite : IsFiniteMeasureOnCompacts area
  area_chart : ∀ i, area.restrict (charts i).source =
    (volume.withDensity (coareaAreaDensity (position ∘ inverse i) (charts i).target)).map (inverse i)

namespace ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  (S : ProperImmersedSurfaceSlice M E)

@[expose] public noncomputable def meanCurvature : M → E :=
  materialMeanCurvature S.charts S.inverse S.cover S.position

public theorem continuous_meanCurvature : Continuous S.meanCurvature :=
  continuous_materialMeanCurvature S.charts S.inverse S.cover S.position
    S.inverse_eq S.transitions S.smooth S.frameIndependent

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
