module

import LeanGeometry.Ilmanen1995.SheetCenterGraph
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenSheetCenterGraph

open LeanGeometry.Ilmanen1995

open MeasureTheory Set Metric

local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p q : E} {s η ε δ : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {θ : E → ℝ} {A : Set E} {τ : A → SurfacePlane E}

theorem prescribed_center_graph_client
    (hc : HasLocalUnitComponents W θ p s V)
    (hg : HasSurfaceTangentGraph W A θ τ)
    {a : ℝ} {M : Type*} [TopologicalSpace M] [ChartedSpace P M] [MeasurableSpace M]
    [BorelSpace M] {X : ℕ → ProperImmersedSurfaceSlice M E}
    (he : HasEmbeddedComponentSequence X p a s η V)
    (hη : 0 < η) (j : Fin m) (hdim : Module.finrank ℝ E = 3)
    (hsmall : s * (‖p‖ + s) ≤ ε) (hε : ε ≤ 1/1024)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/512)
    (herr : ε ^ 2 + 2048 * (324 * (η + ε / 128)) ≤ δ ^ 2) :
    ∃ (e : OrthonormalBasis (Fin 3) ℝ E) (u : P → ℝ),
      let z := frameCoord e p
      let Ω := ball z (3 * (s / 1024))
      frameGraphParam e u z = p ∧ D u z = 0 ∧ IsClassicalShrinkerGraphOn u Ω ∧
      frameGraphParam e u '' Ω ⊆ (surfaceVarifoldMass (V j)).support ∧
      (∀ y ∈ Ω, ‖D u y‖ ≤ quantitativeCGrad) ∧
      (∀ y ∈ Ω, s * ‖D (D u) y‖ ≤ 8192 * δ) ∧
      (surfaceVarifoldMass (V j)).support ∩ ball p (s / 102400) ⊆ frameGraphParam e u '' Ω := by
  have hs := hc.1
  exact (hc.sheets he hη).prescribed_center_graph hg hη j hdim hsmall hε hδ hδ' herr
    ⟨(hc.2.2.1 j).1, mem_ball_self (by positivity)⟩

assert_no_sorry frameCoord_graph_apply
assert_no_sorry transversePoints
assert_no_sorry frameGraphParam_mem_transversePoints
assert_no_sorry HasUnitSmoothShrinkerGraphAt.transverse_graph
assert_no_sorry exists_uniform_graph_extension
assert_no_sorry exists_extended_shrinker_graph
assert_no_sorry IsLocalComponentSum.integral_graphNormal_eq_of_area
assert_no_sorry HasLocalUnitSheets.area
assert_no_sorry HasLocalUnitSheets.support_inter_ball

assert_no_sorry HasLocalUnitSheets.smooth_graph

assert_no_sorry HasLocalUnitSheets.radialExcess_le

assert_no_sorry HasLocalUnitSheets.integral_graphNormal_eq

assert_no_sorry HasLocalUnitSheets.graphDefect_le

assert_no_sorry HasLocalUnitSheets.selected_curvature_le

assert_no_sorry HasLocalUnitSheets.intrinsic_curvature_le

assert_no_sorry exists_uniform_sheet_curvature_threshold
assert_no_sorry square_image_small

assert_no_sorry HasLocalUnitSheets.graph_patches_inter

assert_no_sorry HasLocalUnitSheets.support_subset_graph

assert_no_sorry HasLocalUnitSheets.prescribed_center_graph

assert_no_sorry prescribed_center_graph_client

end LeanGeometryTests.IlmanenSheetCenterGraph
