module

public import LeanGeometry.Ilmanen1995.MeshCollarSideGluing
public import LeanGeometry.Ilmanen1995.MaterialSimplicialEuler
public import LeanGeometry.Ilmanen1995.PeriodicChordCoreIncidence
import Mathlib.SetTheory.Cardinal.Finite

/-! # Euler count of the actual refined collar attachment -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Geometry Set
open scoped Topology

local notation "Plane" => Schoenflies.Plane
local notation "Param" => ℝ × ℝ

private noncomputable def geometricVerticesEquivSingletonFaces
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : SimplicialComplex ℝ V) [Finite K.faces] :
    K.vertices ≃ geometricFacesOfCard K 1 := by
  classical
  let f (v : K.vertices) : geometricFacesOfCard K 1 :=
    ⟨{v.val},mem_geometricFacesOfCard.mpr ⟨K.mem_vertices.mp v.property,Finset.card_singleton _⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro v w h
    exact Subtype.ext (Finset.singleton_inj.mp (congrArg Subtype.val h))
  · rintro ⟨s,hs⟩
    have hs' := mem_geometricFacesOfCard.mp hs
    obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp hs'.2
    exact ⟨⟨v,K.mem_vertices.mpr hs'.1⟩,rfl⟩

private noncomputable def geometricEdgesEquivInteriorOrFrontier
    (K : SimplicialComplex ℝ Param) [Finite K.faces] :
    MeshInteriorEdge K ⊕ MeshFrontierEdge K ≃ geometricFacesOfCard K 2 := by
  classical
  let S := geometricFacesOfCard K 2
  let P : Set S := {s | ¬ convexHull ℝ (s.val : Set Param) ⊆ frontier K.space}
  let f : MeshInteriorEdge K ≃ P :=
    { toFun := fun s ↦ ⟨⟨s.val,mem_geometricFacesOfCard.mpr ⟨s.property.1,s.property.2.1⟩⟩,s.property.2.2⟩
      invFun := fun s ↦ ⟨s.val.val,(mem_geometricFacesOfCard.mp s.val.property).1,
        (mem_geometricFacesOfCard.mp s.val.property).2,s.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let g : MeshFrontierEdge K ≃ (Pᶜ : Set S) :=
    { toFun := fun s ↦ ⟨⟨s.val,mem_geometricFacesOfCard.mpr ⟨s.property.1,s.property.2.1⟩⟩,
        fun h ↦ h s.property.2.2⟩
      invFun := fun s ↦ ⟨s.val.val,(mem_geometricFacesOfCard.mp s.val.property).1,
        (mem_geometricFacesOfCard.mp s.val.property).2,of_not_not s.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Equiv.sumCongr f g).trans (@Equiv.sumCompl _ P (Classical.decPred _))

private def geometricTriangleFacesEquiv
    (K : SimplicialComplex ℝ Param) [Finite K.faces] :
    PlanarMeshFace K ≃ geometricFacesOfCard K 3 :=
  Equiv.subtypeEquivRight (fun _ ↦ mem_geometricFacesOfCard.symm)

/-- Attaching the two real triangles over each refined boundary chord
preserves the native Euler count. The assembled vertex, interior-edge,
outer-edge, and face types are the ones used by the actual side and
corner assembly. The bijection identifying refined chords is with
the true frontier edges of the core. -/
public theorem meshCollar_eulerCount_eq_geometricSurfaceEuler
    (J : SimplicialComplex ℝ Param) [Finite J.faces] {Chord : Type*}
    (refined : Chord ≃ MeshFrontierEdge J) :
    let T := PlanarMeshFace J ⊕ (Chord × Bool)
    let EI := MeshInteriorEdge J ⊕ ((Chord ⊕ Chord) ⊕ Chord)
    ((Nat.card J.vertices : ℤ) + Nat.card Chord - Nat.card EI - Nat.card Chord + Nat.card T) =
      geometricSurfaceEuler J := by
  let V := geometricVerticesEquivSingletonFaces J
  let E := geometricEdgesEquivInteriorOrFrontier J
  let F := geometricTriangleFacesEquiv J
  let : Finite (PlanarMeshFace J) := Finite.of_equiv _ F.symm
  let : Finite (MeshInteriorEdge J ⊕ MeshFrontierEdge J) := Finite.of_equiv _ E.symm
  let : Finite (MeshInteriorEdge J) := Finite.of_injective (Sum.inl : MeshInteriorEdge J → MeshInteriorEdge J ⊕ MeshFrontierEdge J) Sum.inl_injective
  let : Finite (MeshFrontierEdge J) := Finite.of_injective (Sum.inr : MeshFrontierEdge J → MeshInteriorEdge J ⊕ MeshFrontierEdge J) Sum.inr_injective
  let : Finite Chord := Finite.of_equiv _ refined.symm
  have hv := Nat.card_congr V
  have he := Nat.card_congr E
  have hf := Nat.card_congr F
  have hr := Nat.card_congr refined
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe] at hv hf
  simp only [Nat.card_sum,Nat.card_eq_fintype_card,Fintype.card_coe] at he
  dsimp only
  rw [Nat.card_sum,Nat.card_sum,Nat.card_sum,Nat.card_sum,Nat.card_prod]
  simp only [Nat.card_eq_fintype_card,Fintype.card_bool]
  unfold geometricSurfaceEuler
  omega

/-- Cartesian transport preserves the core's actual Euler count, via
the induced homeomorphism of genuine geometric realizations. -/
public theorem geometricSurfaceEuler_transportMeshToCartesian
    (o : Plane ≃L[ℝ] Param) [DecidableEq Param] (K : SimplicialComplex ℝ Plane)
    [Finite K.faces] (hPure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3) :
    let J := transportMeshToCartesian o K
    letI : Finite J.faces := (transportMeshToCartesian_frontier_data o K (Set.toFinite _) hPure).1.to_subtype
    geometricSurfaceEuler J = geometricSurfaceEuler K := by
  intro J
  obtain ⟨hJFin,hJPure,-⟩ := transportMeshToCartesian_frontier_data o K (Set.toFinite _) hPure
  let : Finite J.faces := hJFin.to_subtype
  have hDimK (s : Finset Plane) (hs : s ∈ K.faces) : s.card ≤ 3 := by
    obtain ⟨t,_ht,hSub,hSize⟩ := hPure s hs
    exact (Finset.card_le_card hSub).trans_eq hSize
  have hDimJ (s : Finset Param) (hs : s ∈ J.faces) : s.card ≤ 3 := by
    obtain ⟨t,_ht,hSub,hSize⟩ := hJPure s hs
    exact (Finset.card_le_card hSub).trans_eq hSize
  have e : K.space ≃ₜ J.space :=
    (o.toHomeomorph.image K.space).trans (Homeomorph.setCongr (transportMeshToCartesian_space o K).symm)
  rw [← materialEulerCharacteristic_geometricSpace_eq_geometricSurfaceEuler J hDimJ,
    ← materialEulerCharacteristic_geometricSpace_eq_geometricSurfaceEuler K hDimK]
  exact materialEulerCharacteristic_congr e.symm

/-- Substituting the exact refined polygon data into the side and
vertex index types gives the Euler count of the original untransported
simplicial core. No count is postulated for the collar pieces. -/
public theorem refinedPolygon_meshCollar_eulerCount
    {m : ℕ} (o : Plane ≃L[ℝ] Param) [DecidableEq Plane] [DecidableEq Param]
    (P : Schoenflies.PrePolygon m) (K : SimplicialComplex ℝ Plane)
    [Finite K.faces] (hPure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (hFrontier : frontier K.space = P.carrier)
    (n : ZMod (m+3) → ℕ) (p : ∀ i, Fin (n i+1) → ℝ)
    (hp : ∀ i, StrictMono (p i)) (hp₀ : ∀ i, p i 0 = 0)
    (hp₁ : ∀ i, p i (Fin.last (n i)) = 1)
    (hEdge : ∀ (i : ZMod (m+3)) (j : Fin (n i)),
      ({lineMap (P.vertex i) (P.vertex (i+1)) (p i j.castSucc),
        lineMap (P.vertex i) (P.vertex (i+1)) (p i j.succ)} : Finset Plane) ∈ K.faces)
    (hCover : ∀ i, P.edge i = ⋃ j : Fin (n i),
      segment ℝ (lineMap (P.vertex i) (P.vertex (i+1)) (p i j.castSucc))
        (lineMap (P.vertex i) (P.vertex (i+1)) (p i j.succ))) :
    let Chord := Σ i : ZMod (m+3), Fin (n i)
    let J := transportMeshToCartesian o K
    let T := PlanarMeshFace J ⊕ (Chord × Bool)
    let EI := MeshInteriorEdge J ⊕ ((Chord ⊕ Chord) ⊕ Chord)
    ((Nat.card J.vertices : ℤ) + Nat.card Chord - Nat.card EI - Nat.card Chord + Nat.card T) =
      geometricSurfaceEuler K := by
  intro Chord J
  obtain ⟨β,-⟩ := exists_refined_polygon_boundary_edge_equiv P K hFrontier n p hp hp₀ hp₁ hEdge hCover
  obtain ⟨hJFin,_hJPure,γ,-⟩ := transportMeshToCartesian_frontier_data o K (Set.toFinite _) hPure
  let : Finite J.faces := hJFin.to_subtype
  exact (meshCollar_eulerCount_eq_geometricSurfaceEuler J (β.trans γ)).trans
    (geometricSurfaceEuler_transportMeshToCartesian o K hPure)

/-- The exact periodic collar attachment deformation retracts
onto the core. In its material product model, the deformation
scales the normal height to zero and fixes the whole core. -/
public theorem exists_homotopyEquiv_periodicCollar_attachment_core
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : OpenPartialHomeomorph V (AddCircle (1 : ℝ) × ℝ)) (g : AddCircle (1 : ℝ) → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hTarget : (univ : Set (AddCircle (1 : ℝ))) ×ˢ Ioo (-R) R ⊆ e.target)
    (hNeg : ∀ θ, g θ ∈ Ioo (-R) 0) (hG : Continuous g)
    (D : Set V) (hD : IsCompact D)
    (hCore : D ∩ collarGraphStrip e g = range (fun θ ↦ e.symm (θ,g θ)))
    : Nonempty (ContinuousMap.HomotopyEquiv D ↥(D ∪ collarGraphStrip e g)) := by
  let B := range (fun θ ↦ e.symm (θ,g θ))
  let Z := D ×ˢ ({0} : Set ℝ) ∪ B ×ˢ Icc (0 : ℝ) 1
  obtain ⟨F,_hDmap,_hBmap⟩ := exists_homeomorph_periodicCollar_attached_core
    e g hR hTarget hNeg hG D hD hCore
  have hBD : B ⊆ D := by
    rw [show B = D ∩ collarGraphStrip e g from hCore.symm]
    exact inter_subset_left
  have hZD (z : Z) : z.val.1 ∈ D := z.property.elim (fun h ↦ h.1) (fun h ↦ hBD h.1)
  let read : C(Z,D) :=
    ⟨fun z ↦ ⟨z.val.1,hZD z⟩,(continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
  let incl : C(D,Z) :=
    ⟨fun x ↦ ⟨(x.val,0),Or.inl ⟨x.property,rfl⟩⟩,
      (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩
  have hRead : read.comp incl = ContinuousMap.id D := by
    ext x
    rfl
  let H (w : unitInterval × Z) : V × ℝ := (w.2.val.1,(w.1 : ℝ)*w.2.val.2)
  have hH (w : unitInterval × Z) : H w ∈ Z := by
    rcases w with ⟨t,z⟩
    rcases z.property with hz|hz
    · exact Or.inl ⟨hz.1,by
        change (t : ℝ)*z.val.2 = 0
        rw [show z.val.2 = 0 from hz.2,mul_zero]⟩
    · exact Or.inr ⟨hz.1,mul_nonneg t.property.1 hz.2.1,(mul_le_of_le_one_left hz.2.1 t.property.2).trans hz.2.2⟩
  have hCont : Continuous H := by
    unfold H
    fun_prop
  let P : ContinuousMap.HomotopyEquiv D Z := {
    toFun := incl
    invFun := read
    left_inv := by rw [hRead]
    right_inv := ⟨{
      toFun := fun w ↦ ⟨H w,hH w⟩
      continuous_toFun := hCont.subtype_mk _
      map_zero_left := fun z ↦ Subtype.ext (by
        change (z.val.1,(0 : ℝ)*z.val.2) = (z.val.1,0)
        rw [zero_mul])
      map_one_left := fun z ↦ Subtype.ext (by
        change (z.val.1,(1 : ℝ)*z.val.2) = z.val
        rw [one_mul]) }⟩ }
  exact ⟨P.trans F.toHomotopyEquiv⟩

/-- Contractibility of the exact assembled periodic region implies
contractibility of the genuine core. -/
public theorem contractibleSpace_core_of_periodicCollar_attachment
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : OpenPartialHomeomorph V (AddCircle (1 : ℝ) × ℝ)) (g : AddCircle (1 : ℝ) → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hTarget : (univ : Set (AddCircle (1 : ℝ))) ×ˢ Ioo (-R) R ⊆ e.target)
    (hNeg : ∀ θ, g θ ∈ Ioo (-R) 0) (hG : Continuous g)
    (D : Set V) (hD : IsCompact D)
    (hCore : D ∩ collarGraphStrip e g = range (fun θ ↦ e.symm (θ,g θ)))
    [ContractibleSpace (D ∪ collarGraphStrip e g : Set V)] :
    ContractibleSpace D := by
  obtain ⟨F⟩ := exists_homotopyEquiv_periodicCollar_attachment_core e g hR hTarget hNeg hG
    D hD hCore
  exact F.contractibleSpace

/-- The singular Euler characteristic of the exact assembled
periodic region equals the genuine finite geometric face count of
the native core. -/
public theorem materialEulerCharacteristic_periodicCollar_eq_geometricSurfaceEuler
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : OpenPartialHomeomorph V (AddCircle (1 : ℝ) × ℝ)) (g : AddCircle (1 : ℝ) → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hTarget : (univ : Set (AddCircle (1 : ℝ))) ×ˢ Ioo (-R) R ⊆ e.target)
    (hNeg : ∀ θ, g θ ∈ Ioo (-R) 0) (hG : Continuous g)
    (K : SimplicialComplex ℝ V) [Finite K.faces]
    (hDim : ∀ s ∈ K.faces, s.card ≤ 3)
    (hCore : K.space ∩ collarGraphStrip e g = range (fun θ ↦ e.symm (θ,g θ))) :
    materialEulerCharacteristic (K.space ∪ collarGraphStrip e g : Set V) =
      geometricSurfaceEuler K := by
  obtain ⟨F⟩ := exists_homotopyEquiv_periodicCollar_attachment_core e g hR hTarget hNeg hG
    K.space (isCompact_geometricSpace K) hCore
  exact (materialEulerCharacteristic_eq_of_homotopyEquiv F.symm).trans
    (materialEulerCharacteristic_geometricSpace_eq_geometricSurfaceEuler K hDim)

/-- A native simplicial core with its actual attached collar in a
contractible region has Euler count one. This uses singular Euler
characteristic of the explicit retract and the genuine geometric
face count. -/
public theorem geometricSurfaceEuler_eq_one_of_contractible_collared_mesh
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : OpenPartialHomeomorph V (AddCircle (1 : ℝ) × ℝ)) (g : AddCircle (1 : ℝ) → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hTarget : (univ : Set (AddCircle (1 : ℝ))) ×ˢ Ioo (-R) R ⊆ e.target)
    (hNeg : ∀ θ, g θ ∈ Ioo (-R) 0) (hG : Continuous g)
    (K : SimplicialComplex ℝ V) [Finite K.faces]
    (hDim : ∀ s ∈ K.faces, s.card ≤ 3)
    (hCore : K.space ∩ collarGraphStrip e g = range (fun θ ↦ e.symm (θ,g θ)))
    [ContractibleSpace (K.space ∪ collarGraphStrip e g : Set V)] :
    geometricSurfaceEuler K = 1 := by
  let : ContractibleSpace K.space := contractibleSpace_core_of_periodicCollar_attachment
    e g hR hTarget hNeg hG K.space (isCompact_geometricSpace K) hCore
  rw [← materialEulerCharacteristic_geometricSpace_eq_geometricSurfaceEuler K hDim]
  exact materialEulerCharacteristic_of_contractible _

end LeanGeometry.Ilmanen1995
