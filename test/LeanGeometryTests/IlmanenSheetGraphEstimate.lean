module

import LeanGeometry.Ilmanen1995.SheetGraphEstimate
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenSheetGraphEstimate

open LeanGeometry.Ilmanen1995

open MeasureTheory Set Metric

local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p q : E} {s η ε δ : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {θ : E → ℝ} {A : Set E} {τ : A → SurfacePlane E}

theorem prescribed_graph_estimate_client
    (hc : HasLocalUnitComponents W θ p s V)
    (hg : HasSurfaceTangentGraph W A θ τ)
    {a : ℝ} {M : Type*} [TopologicalSpace M] [ChartedSpace P M] [MeasurableSpace M]
    [BorelSpace M] {X : ℕ → ProperImmersedSurfaceSlice M E}
    (he : HasEmbeddedComponentSequence X p a s η V)
    (hη : 0 < η) (j : Fin m) (hdim : Module.finrank ℝ E = 3)
    (hsmall : s * (‖p‖ + s) ≤ ε) (hε : ε ≤ 1/1024)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/512)
    (herr : ε ^ 2 + 2048 * (324 * (η + ε / 128)) ≤ δ ^ 2) :
    ∃ (L : Submodule ℝ E) (H : L → E), HasGraphEstimateOnBall (surfaceVarifoldMass (V j)).support
      p L H s (s / 102400) ((2 + s + 8192) * δ) := by
  have hs := hc.1
  have h := (hc.sheets he hη).prescribed_graph_estimate hg hη j hdim hsmall hε hδ hδ' herr
    (q := p) ⟨(hc.2.2.1 j).1, mem_ball_self (by positivity)⟩ le_rfl
  simpa only [div_self hs.ne', mul_one] using h

assert_no_sorry smooth_frame_graph_on_sheet
assert_no_sorry exists_normal_height_of_frame_patch
assert_no_sorry HasLocalUnitSheets.prescribed_graph_estimate
assert_no_sorry prescribed_graph_estimate_client

end LeanGeometryTests.IlmanenSheetGraphEstimate
