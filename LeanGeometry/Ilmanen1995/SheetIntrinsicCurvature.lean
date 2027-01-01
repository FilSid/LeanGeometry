module

public import LeanGeometry.Ilmanen1995.SheetNormalCurvature
public import LeanGeometry.Ilmanen1995.SheetSelectedCurvature
import LeanGeometry.Ilmanen1995.EmbeddedRegularLocus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Intrinsic point selection on a regular unit component

The component itself supplies a continuous curvature function and a local
horizontal graph at each point. The prescribed-scale step still needs to extend
the graph to the indicated parameter radius using the ambient doubling bound.
-/

namespace LeanGeometry.Ilmanen1995
open MeasureTheory Set Metric
open scoped InnerProductSpace
local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : E} {s η ε δ : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {θ : E → ℝ} {A : Set E} {τ : A → SurfacePlane E}

/-- An initial horizontal graph at any regular point, without a prescribed
frame or radius. -/
public theorem HasLocalUnitSheets.exists_horizontal_graph
    (hc : HasLocalUnitSheets W θ p s η V)
    (hg : HasSurfaceTangentGraph W A θ τ) (j : Fin m)
    (hdim : Module.finrank ℝ E = 3) {x : E}
    (hx : x ∈ (surfaceVarifoldMass (V j)).support ∩ ball p s) :
    ∃ (e : OrthonormalBasis (Fin 3) ℝ E) (r : ℝ) (g : P → ℝ),
      0 < r ∧ frameGraphParam e g (frameCoord e x) = x ∧ D g (frameCoord e x) = 0 ∧
      IsClassicalShrinkerGraphOn g (ball (frameCoord e x) r) ∧
      frameGraphParam e g '' ball (frameCoord e x) r ⊆ (surfaceVarifoldMass (V j)).support := by
  have hpatch : HasUnitSmoothShrinkerGraphAt (V j) (ball x (2 * s)) x := by
    obtain ⟨U, f, T, G, K, h, hxU, hU, ht⟩ := hc.smooth_graph hg j hx
    refine ⟨U, f, T, G, K, h, hxU, ?_, ht⟩
    intro y hy
    rw [mem_ball]
    linarith [dist_triangle y p x, mem_ball.mp (hU hy), mem_ball.mp hx.2, dist_comm p x]
  obtain ⟨_, f, _, G, h, hf, _, _, _, _, _, ht, _⟩ := hpatch.tangent_graph
  let Q := chartSurfacePlane G (f x) (h.regular.2.2 _ hf).2.2.2
  obtain ⟨e, he⟩ := exists_tangentAdapted_orthonormalBasis hdim Q
  have hTan : ∀ T : SurfacePlane E,
      HasStrongSurfaceTangent (surfaceVarifoldMass (V j)).support x T →
        ∀ v : E, ⟪T.val v, e 2⟫_ℝ = 0 := by
    intro T hT
    rw [(ht T).mp hT]
    exact he
  obtain ⟨r, _, g, hr, _, _, _, hp, hz, hclass, _, _, _, hi⟩ :=
    quantitativeGraph_of_unitSmoothShrinkerGraphAt (mul_pos (by norm_num) hc.1) e hpatch hTan
  refine ⟨e, r, g, hr, hp, hz, hclass, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (hi y hy).1

/-- Interior bound for the intrinsic maximum normal curvature of a sheet.
Only the existence of a horizontal graph at the selected scale remains as a
graph hypothesis. The size and derivative conditions follow from doubling. -/
public theorem HasLocalUnitSheets.intrinsic_curvature_le_of_horizontal_graph
    (hc : HasLocalUnitSheets W θ p s η V)
    (hg : HasSurfaceTangentGraph W A θ τ)
    (hη : 0 < η) (j : Fin m)
    (hsmall : s * (‖p‖ + s) ≤ ε) (hε : ε ≤ 1/1024)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/512)
    (herr : ε ^ 2 + 2048 * (324 * (η + ε / 128)) ≤ δ ^ 2)
    (hchart : let S := (surfaceVarifoldMass (V j)).support
              let k := supportMaxNormalCurvature S
              ∀ q ∈ S ∩ closedBall p (s/2),
                ∀ L : ℝ, 0 < L → 256 * L ≤ s / 2 - dist q p →
                0 < k q → L * k q ≤ 1/256 →
                (∀ y ∈ S ∩ ball q (8 * L), k y ≤ 2 * k q) →
                ∃ (e : OrthonormalBasis (Fin 3) ℝ E) (z : P) (g : P → ℝ),
                  frameGraphParam e g z = q ∧ D g z = 0 ∧
                  IsClassicalShrinkerGraphOn g (ball z (3 * L)) ∧
                  frameGraphParam e g '' ball z (3 * L) ⊆ S) :
    ∀ x ∈ (surfaceVarifoldMass (V j)).support ∩ ball p (s/4),
      s * supportMaxNormalCurvature (surfaceVarifoldMass (V j)).support x ≤ 2048 * δ := by
  have hk := (hc.continuousOn_supportMaxNormalCurvature hg j).mono
    (inter_subset_inter_right _ (closedBall_subset_ball (half_lt_self hc.1)))
  refine hc.selected_curvature_le hg hη j hk hsmall hε hδ hδ' herr ?_
  intro q hq L hL hsize hpos hcap hd
  obtain ⟨e, z, g, hp, hz, hu, hi⟩ := hchart q hq L hL hsize hpos hcap hd
  refine ⟨e, z, g, hp, hz, hu, hi, ?_⟩
  intro y hy hyq
  apply hc.frameGraphParam_curvature hg j e isOpen_ball hu.1 hi hy
  rw [mem_ball]
  linarith [dist_triangle (frameGraphParam e g y) q p, hc.1]

end LeanGeometry.Ilmanen1995
