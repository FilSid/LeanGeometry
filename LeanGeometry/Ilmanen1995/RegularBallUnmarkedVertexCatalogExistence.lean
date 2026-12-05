module

public import LeanGeometry.Ilmanen1995.RegularBallUnmarkedVertexCatalog

/-! # Boundary points realized by the catalogue at unmarked vertices -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open Filter Function Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1
local notation "N₀" => comap (Subtype.val : I° → ℝ) (𝓝 (0 : ℝ))

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

variable (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
  (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))
  {ι : Type*} [Finite ι] {α : ι → ℝ → M} {V : Set M} {m : ι ⊕ F.Cut → ℕ}
  {q : ∀ k : ι ⊕ F.Cut, Fin (m k+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) V m q)

local notation "Edge" => Σ k, Fin (m k)
local notation "Γ" => Sum.elim α F.path
local notation "A" => MaterialFaceSlitFamily.finalFace F f
local notation "Shore" => MaterialFaceSlitFamily.RefinedBoundaryOpenShore F α q f
local notation "Label" => MaterialFaceSlitFamily.RefinedOpenShoreLabel F α q f

include data in
/-- The selected final face has an actual cut-open boundary point over
a regular unmarked vertex. Every admissible catalogue endpoint there
converges to this point, and exactly two ports meet it. -/
public theorem exists_unmarked_vertex_catalog_corner (hr : 0 ≤ r)
    (j : ℕ) (hChart : F.chart f = materialComplexChart (S.charts j))
    (i : Option (Fin D.n)) (hC2 : ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    {x : M} (hx : x ∈ closure (connectedComponentIn U (F.representative f).val))
    (hi : D.score i x = 0) (hOnly : ∀ k, k ≠ i → D.score k x ≠ 0)
    (hNo : x ∉ F.closedFaceSlits f)
    (hOld : (⋃ k, α k '' I) = D.graph)
    (hVertex : x ∈ periodicGraphVertices Γ q)
    (C : ∀ e : Edge, MaterialOpenEdgeLiftCatalog A
      (fun t : ↥I° ↦ periodicGraphEdgePath Γ q e t.val) (Label e)) :
    let lift (u : Shore × Bool) (t : I°) := (C u.1.1).lift u.1.2 (materialShoreOutgoingParam u.2 t)
    ∃ z : ↥(MaterialCutOpen.boundary A), z.val.project.val = x ∧
      (∀ u : Shore × Bool, periodicEdgeEndpoint Γ q (u.1.1,u.2) = x →
        Tendsto (lift u) N₀ (𝓝 z.val)) ∧
      Nonempty (Bool ≃ {u : Shore × Bool // periodicEdgeEndpoint Γ q (u.1.1,u.2) = x ∧
        Tendsto (lift u) N₀ (𝓝 z.val)}) := by
  intro lift
  obtain ⟨_,c,_,hc,_,_,_,_⟩ :=
    D.exists_unmarked_original_vertex_bank_limits hr F f j hChart i hC2 hx hi hOnly hNo data hOld hVertex
  have hG : x ∈ D.graph := mem_iUnion.mpr ⟨i,hi⟩
  have hNot : x ∉ A := fun h ↦ (connectedComponentIn_subset _ _ h.1).2 hG
  have hB : c ∈ MaterialCutOpen.boundary A :=
    ⟨c.project.property,fun h ↦ hNot (hc ▸ interior_subset h)⟩
  exact ⟨⟨c,hB⟩,hc,D.exists_unmarked_vertex_catalog_limits F f data hr
    j hChart i hC2 hx hi hOnly hNo hOld hVertex C ⟨c,hB⟩ hc⟩

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
