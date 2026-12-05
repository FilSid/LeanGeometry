module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Piecewise

/-! # Pasting compatible parametrizations along a closed seam -/

namespace LeanGeometry.Ilmanen1995

open Function Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

/-- Parametrizations of two closed pieces paste to a homeomorphism of their unions
when both sides parametrize the same intersection, point for point. -/
public theorem exists_homeomorph_union_of_closed_pieces {A B : Set X} {P Q : Set Y}
    (hA : IsClosed A) (hB : IsClosed B) (hK : IsCompact (A ∪ B))
    (a : A ≃ₜ P) (b : B ≃ₜ Q)
    (hSame : ∀ x (hx : x ∈ A) (hy : x ∈ B), (a ⟨x,hx⟩).val = (b ⟨x,hy⟩).val)
    (hOverlap : ∀ x : A, (a x).val ∈ Q → x.val ∈ B) :
    ∃ e : (A ∪ B : Set X) ≃ₜ (P ∪ Q : Set Y),
      (∀ x : A, (e ⟨x.val,Or.inl x.property⟩).val = (a x).val) ∧
      ∀ x : B, (e ⟨x.val,Or.inr x.property⟩).val = (b x).val := by
  classical
  let U := (A ∪ B : Set X)
  let V := (P ∪ Q : Set Y)
  let S : Set U := Subtype.val ⁻¹' A
  let T : Set U := Subtype.val ⁻¹' B
  let F (x : U) : Y := if hx : x.val ∈ A then (a ⟨x.val,hx⟩).val
    else (b ⟨x.val,x.property.resolve_left hx⟩).val
  have hFA (x : U) (hx : x.val ∈ A) : F x = (a ⟨x.val,hx⟩).val := by
    dsimp only [F]
    rw [dite_eq_left hx]
  have hFB (x : U) (hx : x.val ∈ B) : F x = (b ⟨x.val,hx⟩).val := by
    by_cases hz : x.val ∈ A
    · rw [hFA x hz]
      exact hSame x.val hz hx
    · dsimp only [F]
      rw [dite_eq_right hz]
  let f (x : U) : V := ⟨F x, by
    rcases x.property with hx | hx
    · rw [hFA x hx]; exact Or.inl (a ⟨x.val,hx⟩).property
    · rw [hFB x hx]; exact Or.inr (b ⟨x.val,hx⟩).property⟩
  have hFS : ContinuousOn F S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : Continuous (fun x : S ↦ (⟨x.val.val,x.property⟩ : A)) :=
      ((continuous_subtype_val : Continuous (Subtype.val : U → X)).comp
        (continuous_subtype_val : Continuous (Subtype.val : S → U))).subtype_mk _
    exact (continuous_subtype_val.comp (a.continuous.comp h)).congr
      (fun x ↦ (hFA x.val x.property).symm)
  have hFT : ContinuousOn F T := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : Continuous (fun x : T ↦ (⟨x.val.val,x.property⟩ : B)) :=
      ((continuous_subtype_val : Continuous (Subtype.val : U → X)).comp
        (continuous_subtype_val : Continuous (Subtype.val : T → U))).subtype_mk _
    exact (continuous_subtype_val.comp (b.continuous.comp h)).congr
      (fun x ↦ (hFB x.val x.property).symm)
  have hST : S ∪ T = univ := eq_univ_of_forall fun x ↦ x.property
  have hCont : Continuous F := by
    rw [← continuousOn_univ,← hST]
    exact hFS.union_of_isClosed hFT (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val)
  have hCross {x y : U} (hx : x.val ∈ A) (hy : y.val ∈ B) (h : F x = F y) : x = y := by
    have hxy : (a ⟨x.val,hx⟩).val = (b ⟨y.val,hy⟩).val :=
      (hFA x hx).symm.trans (h.trans (hFB y hy))
    have hxB : x.val ∈ B := hOverlap ⟨x.val,hx⟩ (hxy.symm ▸ (b ⟨y.val,hy⟩).property)
    have he : b ⟨x.val,hxB⟩ = b ⟨y.val,hy⟩ :=
      Subtype.ext ((hFB x hxB).symm.trans (h.trans (hFB y hy)))
    exact Subtype.ext (congrArg ((↑) : B → X) (b.injective he))
  have hi : Injective f := by
    intro x y h
    have hxy : F x = F y := congrArg Subtype.val h
    rcases x.property with hx | hx <;> rcases y.property with hy | hy
    · have hEq : a ⟨x.val,hx⟩ = a ⟨y.val,hy⟩ :=
        Subtype.ext ((hFA x hx).symm.trans (hxy.trans (hFA y hy)))
      exact Subtype.ext (congrArg ((↑) : A → X) (a.injective hEq))
    · exact hCross hx hy hxy
    · exact (hCross hy hx hxy.symm).symm
    · have hEq : b ⟨x.val,hx⟩ = b ⟨y.val,hy⟩ :=
        Subtype.ext ((hFB x hx).symm.trans (hxy.trans (hFB y hy)))
      exact Subtype.ext (congrArg ((↑) : B → X) (b.injective hEq))
  have hs : Surjective f := by
    intro y
    rcases y.property with hy | hy
    · obtain ⟨x,hx⟩ := a.surjective ⟨y.val,hy⟩
      refine ⟨⟨x.val,Or.inl x.property⟩,Subtype.ext ?_⟩
      exact (hFA _ x.property).trans (congrArg Subtype.val hx)
    · obtain ⟨x,hx⟩ := b.surjective ⟨y.val,hy⟩
      refine ⟨⟨x.val,Or.inr x.property⟩,Subtype.ext ?_⟩
      exact (hFB _ x.property).trans (congrArg Subtype.val hx)
  let : CompactSpace U := isCompact_iff_compactSpace.mp hK
  let e := (hCont.subtype_mk _).homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi,hs⟩)
  exact ⟨e,fun x ↦ hFA _ x.property,fun x ↦ hFB _ x.property⟩

end LeanGeometry.Ilmanen1995
