module

public import LeanGeometry.Ilmanen1995.CutOpenCollarTrim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Compressing a genuine collar into the interior of the cut-open space -/

@[expose] public section

namespace LeanGeometry.Ilmanen1995

open Set Function Topology
open scoped unitInterval

/-- The affine inward change of height, fixing the upper seam. -/
def collarHeight (a t : I) : I :=
  ⟨a.val + (1-a.val) * t.val, by
    have ha := a.property
    have ht := t.property
    exact ⟨add_nonneg ha.1 (mul_nonneg (sub_nonneg.mpr ha.2) ht.1),
      by nlinarith [mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr ha.2)]⟩⟩

private theorem collarHeight_injective {a : I} (ha : a < 1) : Injective (collarHeight a) := by
  intro x y h
  have he : a.val + (1-a.val)*x.val = a.val + (1-a.val)*y.val := congrArg Subtype.val h
  exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt ha)) (add_left_cancel he))

private theorem collarHeight_continuous (a : I) : Continuous (collarHeight a) :=
  (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _

private theorem collarHeight_one (a : I) : collarHeight a 1 = 1 := by
  apply Subtype.ext
  change a.val + (1-a.val)*1 = 1
  ring

@[simp] theorem collarHeight_zero (a : I) : collarHeight a 0 = a := by
  apply Subtype.ext
  change a.val + (1-a.val)*0 = a.val
  ring

private theorem range_collarHeight {a : I} (ha : a < 1) :
    range (collarHeight a) = Ici a := by
  have hD : 0 < 1-a.val := sub_pos.mpr ha
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    change a.val ≤ a.val + (1-a.val)*t.val
    exact le_add_of_nonneg_right (mul_nonneg hD.le t.property.1)
  · intro t ht
    let u := (t.val-a.val)/(1-a.val)
    have hu : u ∈ I := ⟨div_nonneg (sub_nonneg.mpr ht) hD.le,
      (div_le_one₀ hD).mpr (sub_le_sub_right t.property.2 _)⟩
    refine ⟨⟨u,hu⟩,Subtype.ext ?_⟩
    change a.val+(1-a.val)*u = t.val
    dsimp only [u]
    field_simp
    ring

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
  [T2Space X] [CompactSpace B]

/-- Compress the closed collar onto its upper band, keeping the rest
fixed. The map is a continuous injection. Its range is exactly the
complement of the removed part of the collar. -/
theorem exists_collar_inward_push (c : B × I → X) (hc : Continuous c) (hInj : Injective c)
    (hCollarOpen : IsOpen (c '' ((univ : Set B) ×ˢ Iio (1 : I))))
    (a : I) (ha : a < 1) :
    ∃ f : X → X, Continuous f ∧ Injective f ∧
      (∀ b t, f (c (b,t)) = c (b,collarHeight a t)) ∧
      (∀ x ∉ range c, f x = x) ∧
      range f = (c '' ((univ : Set B) ×ˢ Iio a))ᶜ := by
  classical
  let H := (hc.isClosedEmbedding hInj).isEmbedding.toHomeomorph
  let g (z : B × I) := c (z.1,collarHeight a z.2)
  have hG : Continuous g := hc.comp (continuous_fst.prodMk ((collarHeight_continuous a).comp continuous_snd))
  let f (x : X) := if h : x ∈ range c then g (H.symm ⟨x,h⟩) else x
  have hd (z : B × I) : f (c z) = g z := by
    rw [show f (c z) = (if h : c z ∈ range c then g (H.symm ⟨c z,h⟩) else c z) from rfl,
      dite_eq_left (mem_range_self z),Topology.IsEmbedding.toHomeomorph_symm_apply]
  have hAway {x : X} (hx : x ∉ range c) : f x = x := by
    dsimp only [f]
    exact dite_eq_right hx
  let D := (c '' ((univ : Set B) ×ˢ Iio (1 : I)))ᶜ
  have hD (x : X) (hx : x ∈ D) : f x = x := by
    by_cases hm : x ∈ range c
    · obtain ⟨⟨b,t⟩,rfl⟩ := hm
      have ht : t = 1 := eq_of_le_of_not_lt t.property.2
        (fun hn ↦ hx ⟨(b,t),⟨mem_univ b,hn⟩,rfl⟩)
      rw [ht,hd]
      exact congrArg (fun t ↦ c (b,t)) (collarHeight_one a)
    · exact hAway hm
  have hCont : Continuous f := by
    have hFRange : ContinuousOn f (range c) := by
      rw [continuousOn_iff_continuous_domRestrict]
      apply (hG.comp H.symm.continuous).congr
      intro x
      change g (H.symm x) = f x.val
      symm
      dsimp only [f]
      exact dite_eq_left x.property
    have hFD : ContinuousOn f D := continuous_id.continuousOn.congr hD
    have hCov : range c ∪ D = univ := eq_univ_of_forall fun x ↦ by
      by_cases hx : x ∈ range c
      · exact Or.inl hx
      · exact Or.inr (fun h ↦ hx (image_subset_range _ _ h))
    rw [← continuousOn_univ,← hCov]
    exact hFRange.union_of_isClosed hFD (isCompact_range hc).isClosed hCollarOpen.isClosed_compl
  have hGinj : Injective g := by
    intro z w he
    have hCore := hInj he
    have hLeft := congrArg (fun z : B × I ↦ z.1) hCore
    have hRight := congrArg (fun z : B × I ↦ z.2) hCore
    exact Prod.ext hLeft (collarHeight_injective ha hRight)
  have hFInj : Injective f := by
    intro x y hEq
    by_cases hx : x ∈ range c
    · obtain ⟨z,rfl⟩ := hx
      rw [hd] at hEq
      by_cases hy : y ∈ range c
      · obtain ⟨w,rfl⟩ := hy
        rw [hd] at hEq
        exact congrArg c (hGinj hEq)
      · exact False.elim (hy ((hAway hy ▸ hEq) ▸ mem_range_self _))
    · rw [hAway hx] at hEq
      by_cases hy : y ∈ range c
      · obtain ⟨w,rfl⟩ := hy
        rw [hd] at hEq
        exact False.elim (hx (hEq.symm ▸ mem_range_self _))
      · exact hEq.trans (hAway hy)
  refine ⟨f,hCont,hFInj,fun b t ↦ hd (b,t),fun _ ↦ hAway,?_⟩
  apply Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    by_cases hx : x ∈ range c
    · obtain ⟨⟨b,t⟩,rfl⟩ := hx
      rw [hd]
      rintro ⟨⟨b',t'⟩,ht',he⟩
      have hSame : t' = collarHeight a t := congrArg Prod.snd (hInj he)
      have hGe : collarHeight a t ∈ Ici a := range_collarHeight ha ▸ mem_range_self t
      have hLe : a ≤ collarHeight a t := hGe
      exact ht'.2.not_ge (hSame.symm ▸ hLe)
    · rw [hAway hx]
      exact fun h ↦ hx (image_subset_range _ _ h)
  · intro x hx
    by_cases hxc : x ∈ range c
    · obtain ⟨⟨b,t⟩,rfl⟩ := hxc
      have ht : a ≤ t := le_of_not_gt (fun ht ↦ hx ⟨(b,t),⟨mem_univ b,ht⟩,rfl⟩)
      have hMem : t ∈ Ici a := ht
      obtain ⟨u,hu⟩ := ((range_collarHeight ha).symm ▸ hMem : t ∈ range (collarHeight a))
      exact ⟨c (b,u),by rw [hd]; exact congrArg (fun s ↦ c (b,s)) hu⟩
    · exact ⟨x,hAway hxc⟩

end LeanGeometry.Ilmanen1995
