module

public import LeanGeometry.Ilmanen1995.MeshCollarEulerCount
public import LeanGeometry.Ilmanen1995.PolygonCoreEuler
import all LeanGeometry.Ilmanen1995.MeshCollarEulerCount

/-! # Euler count of the center-refined core and its actual strip triangles -/

namespace LeanGeometry.Ilmanen1995

open Function Geometry Set Topology
open scoped unitInterval

local notation "Param" => ℝ × ℝ
local notation "Plane" => Schoenflies.Plane
local notation "S¹" => AddCircle (1 : ℝ)

/-- Forget the choice of incident side while retaining the physical old
edge shared by its one or two original triangles. -/
@[expose] public def meshCoreSideEdge (J : SimplicialComplex ℝ Param) :
    ((MeshInteriorEdge J × Fin 2) ⊕ MeshFrontierEdge J) →
      MeshInteriorEdge J ⊕ MeshFrontierEdge J
  | .inl (e,_) => .inl e
  | .inr e => .inr e

/-- One fan triangle for each child of each oriented original face side.
Its corresponding radial spoke goes to the first endpoint of that child. -/
public abbrev coreFanFaceIndex (J : SimplicialComplex ℝ Param)
    (side : PlanarMeshFace J × Fin 3 ≃
      (MeshInteriorEdge J × Fin 2) ⊕ MeshFrontierEdge J)
    (n : MeshInteriorEdge J ⊕ MeshFrontierEdge J → ℕ) :=
  Σ f : PlanarMeshFace J, Σ s : Fin 3, Fin (n (meshCoreSideEdge J (side (f,s))))

/-- The conforming lower edges of the annulus, each carrying one panel. -/
public abbrev coreFanCollarChordIndex (J : SimplicialComplex ℝ Param)
    (n : MeshInteriorEdge J ⊕ MeshFrontierEdge J → ℕ) :=
  Σ e : MeshFrontierEdge J, Fin (n (.inr e))

/-- The first child of each old edge accounts for the edge itself.
The subsequent children are indexed by the new interior subdivision
vertices of that edge. -/
public def subdividedEdgeEquiv_oldEdge_or_splitVertex {J : Type*}
    (n : J → ℕ) (hn : ∀ e, 0 < n e) :
    (Σ i : J, Fin (n i)) ≃ J ⊕ (Σ i : J, Fin (n i-1)) := by
  let E := Equiv.sigmaCongrRight fun i ↦
    (finCongr (show n i = 1 + (n i-1) by have := hn i; omega)).trans finSumFinEquiv.symm
  exact E.trans ((Equiv.sigmaSumDistrib (fun _ ↦ Fin 1) (fun i ↦ Fin (n i-1))).trans
    (Equiv.sumCongr (Equiv.sigmaUnique _ _) (Equiv.refl _)))

/-- Split the true edges, put one center in every old triangle, then
attach the two triangles over each refined frontier chord. A new core
vertex is an edge split or an old-face center. The interior edges are
the shared core children, the center spokes and the two strip seams
per chord. Each outer chord contributes one outer vertex and edge.
These are exactly the finite types in the displayed Euler count. -/
public theorem coreFanCollar_eulerCount_eq_geometricSurfaceEuler
    (J : SimplicialComplex ℝ Param) [Finite J.faces]
    (side : PlanarMeshFace J × Fin 3 ≃
      (MeshInteriorEdge J × Fin 2) ⊕ MeshFrontierEdge J)
    (n : MeshInteriorEdge J ⊕ MeshFrontierEdge J → ℕ) (hn : ∀ e, 0 < n e) :
    let E := MeshInteriorEdge J ⊕ MeshFrontierEdge J
    let C := coreFanCollarChordIndex J n
    let F := coreFanFaceIndex J side n
    let VI := J.vertices ⊕ (PlanarMeshFace J ⊕ (Σ e : E, Fin (n e-1)))
    let EI := (Σ e : E, Fin (n e)) ⊕ (F ⊕ (C × Bool))
    let T := F ⊕ (C × Bool)
    (Nat.card VI : ℤ) + Nat.card C - Nat.card EI - Nat.card C + Nat.card T =
      geometricSurfaceEuler J := by
  intro E C F VI EI T
  let V₀ := geometricVerticesEquivSingletonFaces J
  let E₀ := geometricEdgesEquivInteriorOrFrontier J
  let F₀ := geometricTriangleFacesEquiv J
  let : Finite J.vertices := Finite.of_equiv _ V₀.symm
  let : Finite (PlanarMeshFace J) := Finite.of_equiv _ F₀.symm
  let : Finite (MeshInteriorEdge J ⊕ MeshFrontierEdge J) := Finite.of_equiv _ E₀.symm
  let : Finite (MeshFrontierEdge J) := Finite.of_injective
    (Sum.inr : MeshFrontierEdge J → MeshInteriorEdge J ⊕ MeshFrontierEdge J) Sum.inr_injective
  have hV := Nat.card_congr V₀
  have hE : Nat.card E = Nat.card (geometricFacesOfCard J 2) := Nat.card_congr E₀
  have hF := Nat.card_congr F₀
  have hChildren : Nat.card (Σ e : E, Fin (n e)) =
      Nat.card E + Nat.card (Σ e : E, Fin (n e-1)) := by
    rw [Nat.card_congr (subdividedEdgeEquiv_oldEdge_or_splitVertex n hn),Nat.card_sum]
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe] at hV hE hF
  change (Nat.card (J.vertices ⊕ (PlanarMeshFace J ⊕ (Σ e : E, Fin (n e-1)))) : ℤ) +
    Nat.card C - Nat.card ((Σ e : E, Fin (n e)) ⊕ (F ⊕ (C × Bool))) -
      Nat.card C + Nat.card (F ⊕ (C × Bool)) = _
  simp only [Nat.card_sum,hChildren,Int.natCast_add]
  unfold geometricSurfaceEuler
  omega

/-- For the actual finite planar core and the annulus attached to its
literal polygon ring, the finite fan-and-strip count computes singular
Euler characteristic of the realized material face. The count is valid
for every choice of positive compatible subdivision sizes. -/
public theorem coreFanCollar_eulerCount_eq_materialEulerCharacteristic
    {X : Type*} [TopologicalSpace X]
    (K : SimplicialComplex ℝ Plane) [Finite K.faces]
    (hPure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (o : Plane ≃L[ℝ] Param) [DecidableEq Param]
    (b : S¹ × I → Plane) (hB : IsClosedEmbedding b)
    (hMeet : K.space ∩ range b = range (fun t ↦ b (t,0)))
    (q : ↥(K.space ∪ range b) ≃ₜ X)
    (J : SimplicialComplex ℝ Param) [Finite J.faces]
    (hJ : J = transportMeshToCartesian o K)
    (side : PlanarMeshFace J × Fin 3 ≃
      (MeshInteriorEdge J × Fin 2) ⊕ MeshFrontierEdge J)
    (n : MeshInteriorEdge J ⊕ MeshFrontierEdge J → ℕ) (hn : ∀ e, 0 < n e) :
    let E := MeshInteriorEdge J ⊕ MeshFrontierEdge J
    let C := coreFanCollarChordIndex J n
    let F := coreFanFaceIndex J side n
    let VI := J.vertices ⊕ (PlanarMeshFace J ⊕ (Σ e : E, Fin (n e-1)))
    let EI := (Σ e : E, Fin (n e)) ⊕ (F ⊕ (C × Bool))
    let T := F ⊕ (C × Bool)
    (Nat.card VI : ℤ) + Nat.card C - Nat.card EI - Nat.card C + Nat.card T =
      materialEulerCharacteristic X := by
  subst J
  exact (coreFanCollar_eulerCount_eq_geometricSurfaceEuler _ side n hn).trans
    ((geometricSurfaceEuler_transportMeshToCartesian o K hPure).trans
      (materialEulerCharacteristic_homotopyEquiv_of_polygon_core K b hB hMeet q).2.symm)

end LeanGeometry.Ilmanen1995
