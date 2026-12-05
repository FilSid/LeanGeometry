module

public import LeanGeometry.Ilmanen1995.MaterialSimplicialEuler

/-! # Geometric Euler counts in the material universe -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Geometry Set

universe u v

private noncomputable def equivMesh
    {V : Type v} {W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (o : V ≃L[ℝ] W) [DecidableEq W]
    (K : SimplicialComplex ℝ V) : SimplicialComplex ℝ W := by
  let A := o.toLinearEquiv.toAffineEquiv
  refine { K.toPreAbstractSimplicialComplex.map o with
    indep := ?_
    inter_subset_convexHull := ?_ }
  · rintro _ ⟨t,ht,rfl⟩
    have hp (x : t.image o) : o.symm x.val ∈ t := by
      obtain ⟨v,hv,he⟩ := Finset.mem_image.mp x.property
      rwa [← he,o.symm_apply_apply]
    let b : (t.image o) ↪ t :=
      ⟨fun y ↦ ⟨o.symm y.val,hp y⟩,fun y z he ↦ Subtype.ext (o.symm.injective (congrArg Subtype.val he))⟩
    have he := ((K.indep ht).map' A.toAffineMap A.injective).comp_embedding b
    have hf : (fun (x : t.image o) ↦ A.toAffineMap ((b x).val)) = Subtype.val := by
      funext x
      exact o.apply_symm_apply x.val
    exact hf ▸ he
  · rintro _ _ ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
    have heq (z : Finset V) : convexHull ℝ ((z.image o : Finset W) : Set W) =
        o '' convexHull ℝ (z : Set V) := by
      rw [Finset.coe_image]
      exact (A.toAffineMap.image_convexHull (z : Set V)).symm
    rw [heq,heq,← Set.image_inter o.injective]
    have hd : (((s.image o ∩ t.image o : Finset W)) : Set W) =
        o '' ((s : Set V) ∩ (t : Set V)) := by
      rw [Finset.coe_inter,Finset.coe_image,Finset.coe_image,Set.image_inter o.injective]
    simp only [Finset.coe_inter] at hd
    rw [hd]
    change o '' _ ⊆ convexHull ℝ (A.toAffineMap '' _)
    rw [← A.toAffineMap.image_convexHull]
    exact image_mono (K.inter_subset_convexHull hs ht)

private theorem equivMesh_space
    {V : Type v} {W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (o : V ≃L[ℝ] W) [DecidableEq W]
    (K : SimplicialComplex ℝ V) :
    (equivMesh o K).space = o '' K.space := by
  let A := o.toLinearEquiv.toAffineEquiv
  ext x
  rw [SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨_,⟨s,hs,rfl⟩,hx⟩
    rw [Finset.coe_image] at hx
    change x ∈ convexHull ℝ (A.toAffineMap '' (s : Set V)) at hx
    rw [← A.toAffineMap.image_convexHull] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨y,SimplicialComplex.mem_space_iff.mpr ⟨s,hs,hy⟩,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨s,hs,hy⟩ := SimplicialComplex.mem_space_iff.mp hy
    refine ⟨s.image o,⟨s,hs,rfl⟩,?_⟩
    rw [Finset.coe_image]
    change o y ∈ convexHull ℝ (A.toAffineMap '' (s : Set V))
    rw [← A.toAffineMap.image_convexHull]
    exact mem_image_of_mem o hy

/-- The ordinary finite geometric face counts compute singular Euler
characteristic after a genuine homotopy equivalence to a carrier in the
material universe. Lifting the vertices preserves each finite simplex
cardinality, so no equality of Euler characteristics across coefficient
universes is assumed. -/
public theorem materialEulerCharacteristic_eq_geometricSurfaceEuler_of_core
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : SimplicialComplex ℝ V) [Finite K.faces]
    (hDim : ∀ s ∈ K.faces, s.card ≤ 3)
    {X : Type (max u v)} [TopologicalSpace X] (H : ContinuousMap.HomotopyEquiv K.space X) :
    materialEulerCharacteristic X = geometricSurfaceEuler K := by
  classical
  let o : V ≃L[ℝ] ULift.{u} V := ContinuousLinearEquiv.ulift.symm
  let T := equivMesh o K
  have hTF : T.faces.Finite := (Set.toFinite K.faces).image (Finset.image o)
  let : Finite T.faces := hTF.to_subtype
  have hSize (s : Finset V) : (s.image o).card = s.card :=
    Finset.card_image_of_injective s o.injective
  have hDimT (s : Finset (ULift.{u} V)) (hs : s ∈ T.faces) : s.card ≤ 3 := by
    obtain ⟨t,ht,rfl⟩ := hs
    exact (hSize t).trans_le (hDim t ht)
  have hCard (n : ℕ) : (geometricFacesOfCard T n).card = (geometricFacesOfCard K n).card := by
    have he : geometricFacesOfCard T n = (geometricFacesOfCard K n).image (Finset.image o) := by
      ext s
      rw [mem_geometricFacesOfCard,Finset.mem_image]
      constructor
      · rintro ⟨⟨t,ht,rfl⟩,hc⟩
        exact ⟨t,mem_geometricFacesOfCard.mpr ⟨ht,(hSize t).symm.trans hc⟩,rfl⟩
      · rintro ⟨t,ht,rfl⟩
        obtain ⟨ht,hc⟩ := mem_geometricFacesOfCard.mp ht
        exact ⟨⟨t,ht,rfl⟩,(hSize t).trans hc⟩
    rw [he,Finset.card_image_of_injective _ (Finset.image_injective o.injective)]
  let A : K.space ≃ₜ T.space :=
    (o.toHomeomorph.image K.space).trans (Homeomorph.setCongr (equivMesh_space o K).symm)
  let J := H.symm.trans A.toHomotopyEquiv
  rw [materialEulerCharacteristic_eq_of_homotopyEquiv J,
    materialEulerCharacteristic_geometricSpace_eq_geometricSurfaceEuler T hDimT]
  unfold geometricSurfaceEuler
  rw [hCard,hCard,hCard]

end LeanGeometry.Ilmanen1995
