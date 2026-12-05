module

public import LeanGeometry.Ilmanen1995.CutOpenCollarPlanarRealization
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith

/-! # A two-sided physical band at a positive depth of the material collar -/

namespace LeanGeometry.Ilmanen1995

open Set Function Topology
open scoped unitInterval

/-- Convert signed band height to collar depth. The endpoints only affect
the total extension of this map outside the open band. -/
@[expose] public def collarBandDepth (a : I) (h : ℝ) : I :=
  ⟨max 0 (min 1 (a.val - h)), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

public theorem collarBandDepth_val {a : I} {h : ℝ}
    (hh : h ∈ Ioo (a.val - 1) a.val) : (collarBandDepth a h).val = a.val - h := by
  change max 0 (min 1 (a.val - h)) = _
  rw [min_eq_right (by linarith [hh.1]),max_eq_right (by linarith [hh.2])]

private theorem continuous_collarBandDepth (a : I) : Continuous (collarBandDepth a) :=
  (continuous_const.max (continuous_const.min (continuous_const.sub continuous_id))).subtype_mk _

variable {B X Y : Type*} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]

/-- Both sides of a positive-depth level are in the actual projected
open collar. Signed height increases towards the original boundary.
The phase is the original boundary visit, even if distinct visits
have identical projection at depth zero. -/
public theorem exists_positive_collar_band
    {V : Set X} (hV : IsOpen V) (p : X → Y)
    (hP : IsOpenEmbedding (fun x : V ↦ p x.val))
    (c : B × I → X) (hC : IsEmbedding c)
    (hOpen : IsOpen (c '' ((univ : Set B) ×ˢ Iio (1 : I))))
    (hPos : ∀ b t, 0 < t → c (b,t) ∈ V) (a : I)
    [Nonempty B] [Nonempty Y] :
    ∃ e : OpenPartialHomeomorph Y (B × ℝ),
      e.target = (univ : Set B) ×ˢ Ioo (a.val - 1) a.val ∧
      (∀ z ∈ e.target, e.symm z = p (c (z.1,collarBandDepth a z.2))) ∧
      e.source = (fun z : B × I ↦ p (c z)) '' ((univ : Set B) ×ˢ Ioo (0 : I) 1) := by
  let T := (univ : Set B) ×ˢ Ioo (a.val-1) a.val
  let Q := (univ : Set B) ×ˢ Ioo (0 : I) 1
  let S := (univ : Set B) ×ˢ Iio (1 : I)
  have hTS : IsOpen T := isOpen_univ.prod isOpen_Ioo
  have hQS : Q ⊆ S := fun _ hz ↦ ⟨hz.1,hz.2.2⟩
  have hQ : IsOpen Q := isOpen_univ.prod isOpen_Ioo
  have hCS : IsOpenEmbedding (fun z : S ↦ c z.val) := by
    refine ⟨hC.comp IsEmbedding.subtypeVal,?_⟩
    change IsOpen (range (c ∘ (Subtype.val : S → B × I)))
    rwa [range_comp,Subtype.range_coe]
  let j (z : Q) : S := ⟨z.val,hQS z.property⟩
  have hj : IsOpenEmbedding j := IsOpenEmbedding.of_comp j
    (isOpen_univ.prod isOpen_Iio).isOpenEmbedding_subtypeVal hQ.isOpenEmbedding_subtypeVal
  let d (z : Q) : V := ⟨c z.val,hPos _ _ z.property.2.1⟩
  have hd : IsOpenEmbedding d := IsOpenEmbedding.of_comp d hV.isOpenEmbedding_subtypeVal
    (hCS.comp hj)
  let C₀ : T ≃ₜ Q :=
    { toFun := fun z ↦ ⟨(z.val.1,collarBandDepth a z.val.2),mem_univ _,by
        change 0 < (collarBandDepth a z.val.2).val ∧ (collarBandDepth a z.val.2).val < 1
        rw [collarBandDepth_val z.property.2]
        exact ⟨by linarith [z.property.2.2],by linarith [z.property.2.1]⟩⟩
      invFun := fun z ↦ ⟨(z.val.1,a.val-z.val.2.val),mem_univ _,by
        exact ⟨by linarith [show z.val.2.val < 1 from z.property.2.2],
          by linarith [show 0 < z.val.2.val from z.property.2.1]⟩⟩
      left_inv := by
        intro z
        apply Subtype.ext
        change (z.val.1,a.val - (collarBandDepth a z.val.2).val) = (z.val.1,z.val.2)
        refine Prod.ext rfl ?_
        change a.val - (collarBandDepth a z.val.2).val = z.val.2
        rw [collarBandDepth_val z.property.2,sub_sub_cancel]
      right_inv := by
        intro z
        apply Subtype.ext
        change (z.val.1,collarBandDepth a (a.val-z.val.2.val)) = (z.val.1,z.val.2)
        refine Prod.ext rfl (Subtype.ext ?_)
        rw [collarBandDepth_val (show a.val-z.val.2.val ∈ Ioo (a.val-1) a.val from
          ⟨by linarith [show z.val.2.val < 1 from z.property.2.2],
            by linarith [show 0 < z.val.2.val from z.property.2.1]⟩),sub_sub_cancel]
      continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_collarBandDepth a).comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
      continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_const.sub (continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val)))).subtype_mk _ }
  let F (z : B × ℝ) := p (c (z.1,collarBandDepth a z.2))
  have hFE : IsOpenEmbedding (T.domRestrict F) := (hP.comp hd).comp C₀.isOpenEmbedding
  have hFI : InjOn F T := fun x hx y hy he ↦
    congrArg Subtype.val (hFE.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) he)
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict (hFI.toPartialEquiv F T)
    (continuousOn_iff_continuous_domRestrict.mpr hFE.continuous) hFE.isOpenMap hTS
  refine ⟨e.symm,rfl,fun _ _ ↦ rfl,?_⟩
  change F '' T = _
  have heq : T.domRestrict F = (fun z : Q ↦ p (c z.val)) ∘ C₀ := rfl
  rw [← range_domRestrict,heq,range_comp,C₀.surjective.range_eq,image_univ]
  rw [show (fun z : Q ↦ p (c z.val)) = (fun z : B × I ↦ p (c z)) ∘ Subtype.val from rfl,
    range_comp,Subtype.range_coe]

/-- The zero level of the signed band is the literal frontier of the
compact trim. Negative signed heights lie on its open interior side. -/
public theorem exists_positive_collar_band_of_trim
    [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace B] [Nonempty B] [Nonempty Y]
    {V : Set X} (hV : IsOpen V) (p : X → Y) (hp : Continuous p)
    (hP : IsOpenEmbedding (fun x : V ↦ p x.val))
    (c : B × I → X) (hC : IsClosedEmbedding c)
    (hZero : range (fun b ↦ c (b,0)) = Vᶜ)
    (hOpen : IsOpen (c '' ((univ : Set B) ×ˢ Iio (1 : I))))
    (hPos : ∀ b t, 0 < t → c (b,t) ∈ V)
    {a : I} (ha : 0 < a) (ha₁ : a < 1) :
    let K := p '' (V \ c '' ((univ : Set B) ×ˢ Iio a))
    ∃ e : OpenPartialHomeomorph Y (B × ℝ),
      e.target = (univ : Set B) ×ˢ Ioo (a.val-1) a.val ∧
      (∀ z ∈ e.target, e.symm z = p (c (z.1,collarBandDepth a z.2))) ∧
      range (fun b : B ↦ e.symm (b,0)) = frontier K ∧
      e.symm '' ((univ : Set B) ×ˢ Ioo (a.val-1) 0) ⊆ interior K := by
  intro K
  obtain ⟨e,hT,hRead,_⟩ := exists_positive_collar_band hV p hP c hC.isEmbedding hOpen hPos a
  obtain ⟨_,hFront,_⟩ := collar_trim_projected_frontier p hp hP c hC.continuous hC.injective
    hZero hOpen ha ha₁
  refine ⟨e,hT,hRead,?_,?_⟩
  · have hx (b : B) : (b,(0 : ℝ)) ∈ e.target := by
      rw [hT]
      exact ⟨mem_univ _,sub_neg.mpr ha₁,ha⟩
    have hz : collarBandDepth a 0 = a :=
      Subtype.ext ((collarBandDepth_val ⟨sub_neg.mpr ha₁,ha⟩).trans (sub_zero _))
    change frontier K = range (fun b ↦ p (c (b,a))) at hFront
    rw [hFront]
    exact congrArg range (funext fun b ↦ by rw [hRead _ (hx b),hz])
  · let W := (univ : Set B) ×ˢ Ioo (a.val-1) 0
    have hW : W ⊆ e.target := by
      rw [hT]
      exact prod_mono_right (Ioo_subset_Ioo le_rfl ha.le)
    have hWO : IsOpen (e.symm '' W) :=
      e.symm.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_Ioo) hW
    apply hWO.subset_interior_iff.mpr
    rintro _ ⟨z,hz,rfl⟩
    have ht : a < collarBandDepth a z.2 := by
      change a.val < (collarBandDepth a z.2).val
      have hzT := hW hz
      rw [hT] at hzT
      rw [collarBandDepth_val hzT.2]
      linarith [hz.2.2]
    rw [hRead _ (hW hz)]
    refine ⟨_,⟨hPos _ _ (ha.trans ht),?_⟩,rfl⟩
    rintro ⟨⟨b,t⟩,ht',he⟩
    exact ht'.2.not_ge (ht.le.trans_eq (congrArg Prod.snd (hC.injective he)).symm)

end LeanGeometry.Ilmanen1995
