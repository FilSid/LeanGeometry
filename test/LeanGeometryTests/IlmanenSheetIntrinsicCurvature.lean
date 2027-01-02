module

import LeanGeometry.Ilmanen1995.SheetIntrinsicCurvature
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenSheetIntrinsicCurvature

open LeanGeometry.Ilmanen1995
open MeasureTheory Set Metric
local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ
assert_no_sorry HasLocalUnitSheets.exists_horizontal_graph
assert_no_sorry HasLocalUnitSheets.intrinsic_curvature_le_of_horizontal_graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : E} {s η ε δ : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {θ : E → ℝ} {A : Set E} {τ : A → SurfacePlane E}

/-- Only the generic extension theorem is conditional. All its geometric
hypotheses follow from the original support, regularity and point selection. -/
private theorem intrinsicCurvatureClient
    (hc : HasLocalUnitSheets W θ p s η V)
    (hg : HasSurfaceTangentGraph W A θ τ)
    (hη : 0 < η) (j : Fin m)
    (hdim : Module.finrank ℝ E = 3)
    (hsmall : s * (‖p‖ + s) ≤ ε) (hε : ε ≤ 1/1024)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/512)
    (herr : ε ^ 2 + 2048 * (324 * (η + ε / 128)) ≤ δ ^ 2)
    (hext : ∀ (e : OrthonormalBasis (Fin 3) ℝ E) {Z : Measure (SurfaceVarifoldPoint E)}
      {U₀ : Set E} {q : E} {L k r : ℝ} {g : P → ℝ}, 0 < L → 0 < k → L*k ≤ 1/256 →
      0 < r → frameGraphParam e g (frameCoord e q) = q → D g (frameCoord e q) = 0 →
      IsClassicalShrinkerGraphOn g (ball (frameCoord e q) r) →
      frameGraphParam e g '' ball (frameCoord e q) r ⊆ (surfaceVarifoldMass Z).support →
      (∀ x ∈ (surfaceVarifoldMass Z).support ∩ ball q (8*L), HasUnitSmoothShrinkerGraphAt Z U₀ x) →
      (∀ (u : P → ℝ) (Ω : Set P), IsOpen Ω → ContDiffOn ℝ 2 u Ω →
        frameGraphParam e u '' Ω ⊆ (surfaceVarifoldMass Z).support →
        ∀ y ∈ Ω, dist (frameGraphParam e u y) q < 8*L →
          chartMaxNormalCurvature (frameGraphParam e u) y ≤ 2*k) →
      ∃ u : P → ℝ, frameGraphParam e u (frameCoord e q) = q ∧ D u (frameCoord e q) = 0 ∧
        IsClassicalShrinkerGraphOn u (ball (frameCoord e q) (3*L)) ∧
        frameGraphParam e u '' ball (frameCoord e q) (3*L) ⊆ (surfaceVarifoldMass Z).support) :
    ∀ x ∈ (surfaceVarifoldMass (V j)).support ∩ ball p (s/4),
      s * supportMaxNormalCurvature (surfaceVarifoldMass (V j)).support x ≤ 2048 * δ := by
  refine hc.intrinsic_curvature_le_of_horizontal_graph hg hη j hsmall hε hδ hδ' herr ?_
  dsimp only
  intro q hq L hL hsize hpos hcap hd
  have hsub : ball q (8 * L) ⊆ ball p s := by
    intro y hy
    rw [mem_ball]
    linarith [dist_triangle y q p, hc.1, mem_ball.mp hy]
  obtain ⟨e, r, g, hr, hp, hz, hu, hi⟩ := hc.exists_horizontal_graph hg j hdim
    ⟨hq.1, closedBall_subset_ball (half_lt_self hc.1) hq.2⟩
  refine ⟨e, frameCoord e q, hext e (U₀ := ball p s) hL hpos hcap hr hp hz hu hi ?_ ?_⟩
  · exact fun _ hx ↦ hc.smooth_graph hg j ⟨hx.1, hsub hx.2⟩
  · intro u Ω ho hs hsu y hy hyq
    have hy' := mem_ball.mpr hyq
    rw [hc.frameGraphParam_curvature hg j e ho hs hsu hy (hsub hy')]
    exact hd _ ⟨hsu (mem_image_of_mem _ hy), hy'⟩

assert_no_sorry intrinsicCurvatureClient
end LeanGeometryTests.IlmanenSheetIntrinsicCurvature
