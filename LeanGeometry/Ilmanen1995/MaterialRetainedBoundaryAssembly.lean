module

public import LeanGeometry.Ilmanen1995.MaterialIndexedClosedBoundaryOccurrence
public import LeanGeometry.Ilmanen1995.MaterialPrefixBoundaryOpenOccurrences

/-! # Assembling the actual retained closed lifts into occurrences -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open Function Set

local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1
local notation "inUnit" => MaterialCutOpen.openUnitParam

variable {M J S : Type*} [TopologicalSpace M] [T2Space M] {U : Set M}
  [Finite (ConnectedComponents ↥U)] [Finite S]
  (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U) (depth : ConnectedComponents ↥U → ℕ)
  (α : J → ℝ → M) {marks : Set M} {n : J ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) marks n p)

local notation "Γ" => Sum.elim α F.path
local notation "G" => max (⋃ i, α i '' (I : Set ℝ)) (F.prefixSlitCarrier depth)
local notation "A" => F.prefixFace f (depth f)
local notation "B" => F.finalFace f

variable (P : MaterialCutOpen.RetainedBoundaryPresentation (F.prefixFace f (depth f)) (F.finalFace f)
      ((⋃ i, α i '' Icc (0 : ℝ) 1) ∪ F.prefixSlitCarrier depth))
  (edge : S → (Σ i : J ⊕ F.Cut, Fin (n i)))
  (lift : S → Icc (0 : ℝ) 1 → ↥(MaterialCutOpen.boundary (F.finalFace f)))
  (hRead : ∀ s t, (lift s t).val.project.val = periodicGraphEdgePath (Sum.elim α F.path) p (edge s) t.val)

local notation "Keep" => F.RetainedBoundaryShore depth edge
local notation "L" => F.retainedBoundaryShoreLift f depth α data P edge lift hRead
local notation "W" => periodicGraphVertices (F.prefixArcs depth α)
  (fun i ↦ p ((F.prefixArcEmbedding depth) i))

/-- Only the actual two-port fibers at retained vertices remain after
restricting the exact closed shores. The occurrence maps obtained from
them retain the literal physical path in its chosen orientation. -/
public theorem exists_retainedBoundaryOccurrence_of_vertex_fibers
    (hLift : ∀ s, Continuous (lift s))
    (hLocal : ∀ x : ↥(closure A), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily A x.val ι))
    (hFull : ∀ z : ↥(MaterialCutOpen.boundary B), z.val.project.val ∉ periodicGraphVertices Γ p →
      ∃! st : S × I°, lift st.1 (inUnit st.2) = z)
    (hCorner : ∀ z : ↥(MaterialCutOpen.boundary A), z.val.project.val ∈ W →
      Nonempty (Bool ≃ {u : Keep × Bool // materialShoreEndpointAt L u = z})) :
    ∃ (k : ℕ) (index : Fin k ≃ Keep) (start : Fin k → Bool) (next : Equiv.Perm (Fin k))
      (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary A)),
      (∀ i t, H (slitBoundaryPoint next i t) = slitDirectedEdgePath L (index i,start i) t) ∧
      ∀ i t, (H (slitBoundaryPoint next i t)).val.project.val =
        slitDirectedEdgePath (materialSlitEdgePath Γ p) (edge (index i).val,start i) t := by
  have hClosed (s : Keep) : Continuous (L s) :=
    F.continuous_retainedBoundaryShoreLift f depth α data P edge lift hRead hLift s
  have hEnds (u : Keep × Bool) : (materialShoreEndpointAt L u).val.project.val ∈ W :=
    F.retainedBoundaryShoreLift_endpoint_mem_vertices f depth α data P edge lift hRead u.1 u.2
  have hAway (s : Keep) (t : I°) : (L s (inUnit t)).val.project.val ∉ W :=
    F.retainedBoundaryShoreLift_open_not_vertex f depth α data P edge lift hRead s t
  have hOpen (z : ↥(MaterialCutOpen.boundary A)) (hz : z.val.project.val ∉ W) :
      ∃! st : Keep × I°, L st.1 (inUnit st.2) = z :=
    F.existsUnique_retainedBoundaryShoreLift_of_nonvertex f depth α data P edge lift hRead hFull z hz
  obtain ⟨k,index,start,next,H,hH⟩ := exists_boundaryOccurrenceHomeomorph_of_indexed_shore_fibers
    L hClosed hLocal hEnds hAway hCorner hOpen
  refine ⟨k,index,start,next,H,hH,?_⟩
  intro i t
  rw [hH]
  cases start i <;> simp only [slitDirectedEdgePath] <;>
    exact F.retainedBoundaryShoreLift_project f depth α data P edge lift hRead (index i) _

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily
