module

public import LeanGeometry.Ilmanen1995.SheetIntrinsicCurvature
public import LeanGeometry.Ilmanen1995.ExtendedShrinkerGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The interior principal curvature estimate at a prescribed radius -/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Set Metric

local notation "P" => ℝ × ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : E} {s η ε δ : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {θ : E → ℝ} {A : Set E} {τ : A → SurfacePlane E}

/-- At the given component radius, almost-unit area bounds and small
shrinker drift force small scale-invariant maximum normal curvature throughout
the quarter ball. All graph radii and rough estimates are obtained internally. -/
public theorem HasLocalUnitSheets.intrinsic_curvature_le
    (hc : HasLocalUnitSheets W θ p s η V)
    (hg : HasSurfaceTangentGraph W A θ τ)
    (hη : 0 < η) (j : Fin m)
    (hdim : Module.finrank ℝ E = 3)
    (hsmall : s * (‖p‖ + s) ≤ ε) (hε : ε ≤ 1/1024)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/512)
    (herr : ε ^ 2 + 2048 * (324 * (η + ε / 128)) ≤ δ ^ 2) :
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
  refine ⟨e, frameCoord e q, exists_extended_shrinker_graph e (U₀ := ball p s) hL hpos hcap hr hp hz hu hi ?_ ?_⟩
  · exact fun _ hx ↦ hc.smooth_graph hg j ⟨hx.1, hsub hx.2⟩
  · intro u Ω ho hs hsu y hy hyq
    have hy' := mem_ball.mpr hyq
    rw [hc.frameGraphParam_curvature hg j e ho hs hsu hy (hsub hy')]
    exact hd _ ⟨hsu (mem_image_of_mem _ hy), hy'⟩

/-- The smallness threshold is independent of the component, the point,
the radius, and the original material sequence. -/
public theorem exists_uniform_sheet_curvature_threshold (α : ℝ) (hα : 0 < α) :
    ∃ β > 0, ∀ {p : E} {s η : ℝ} {m : ℕ}
      {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
      {θ : E → ℝ} {A : Set E} {τ : A → SurfacePlane E},
      HasLocalUnitSheets W θ p s η V → HasSurfaceTangentGraph W A θ τ →
      0 < η → η ≤ β →
      Module.finrank ℝ E = 3 → s * (‖p‖ + s) ≤ β →
      ∀ (j : Fin m) (x : E), x ∈ (surfaceVarifoldMass (V j)).support ∩ ball p (s/4) →
        s * supportMaxNormalCurvature (surfaceVarifoldMass (V j)).support x ≤ α := by
  let δ := min (α / 2048) (1 / 512)
  let β := min (1 / 1024) (δ ^ 2 / 1048576)
  have hd : 0 < δ := by unfold δ; positivity
  have hb : 0 < β := by unfold β; positivity
  refine ⟨β, hb, ?_⟩
  intro p s η m W V θ A τ hc hg hη hη' hdim hsmall j x hx
  have hb' : β ≤ 1 / 1024 := min_le_left ..
  have herr : β ^ 2 + 2048 * (324 * (η + β / 128)) ≤ δ ^ 2 := by
    have hcost : β ≤ δ ^ 2 / 1048576 := min_le_right ..
    linarith [mul_le_mul_of_nonneg_left hb' hb.le]
  exact (hc.intrinsic_curvature_le hg hη j hdim hsmall hb' hd.le (min_le_right ..)
    herr x hx).trans (by linarith [show δ ≤ α / 2048 from min_le_left ..])

end LeanGeometry.Ilmanen1995
