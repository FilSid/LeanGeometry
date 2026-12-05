module

public import LeanGeometry.Ilmanen1995.CutOpenCollarComplement
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.DenselyOrdered

/-! # A compact planar realization cut at a positive collar height

The original projection can identify different boundary visits. The trim
keeps only points above a positive collar height and uses injectivity of
the projection on the interior. The planar frontier is exactly the
positive height section.
-/

@[expose] public section

namespace LeanGeometry.Ilmanen1995

open Set Function Topology
open scoped unitInterval

variable {X Y B : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace B]

/-- A positive level of a closed, embedded collar gives the exact frontier
of the projected compact trim. No identification of the old planar
frontier with the cut-open boundary is needed. -/
theorem collar_trim_projected_frontier {V : Set X} (p : X → Y) (hp : Continuous p)
    (hOpen : IsOpenEmbedding (fun x : V ↦ p x.val))
    (c : B × I → X) (hc : Continuous c) (hInj : Injective c)
    (hZero : range (fun b ↦ c (b,0)) = Vᶜ)
    (hCollarOpen : IsOpen (c '' ((univ : Set B) ×ˢ Iio (1 : I))))
    {a : I} (ha : 0 < a) (ha₁ : a < 1) :
    let K := p '' (V \ c '' ((univ : Set B) ×ˢ Iio a))
    let Z := range (fun b ↦ p (c (b,a)))
    IsCompact K ∧ frontier K = Z ∧ K = closure (interior K) := by
  intro K Z
  let W := c '' ((univ : Set B) ×ˢ Iio a)
  let H := c '' ((univ : Set B) ×ˢ Iic a)
  have hA : IsOpen W := by
    have hC : IsEmbedding c := (hc.isClosedEmbedding hInj).isEmbedding
    have hCut : W = c '' ((univ : Set B) ×ˢ Iio (1 : I)) ∩
        (c '' ((univ : Set B) ×ˢ Iio a)) := by
      rw [inter_eq_right.mpr (image_mono (prod_mono_right (Iio_subset_Iio ha₁.le)))]
    obtain ⟨V', hV', he⟩ := hC.isInducing.isOpen_iff.mp (isOpen_univ.prod isOpen_Iio :
      IsOpen ((univ : Set B) ×ˢ Iio a))
    rw [hCut,← he,image_preimage_eq_inter_range,← inter_assoc,
      inter_eq_left.mpr (inter_subset_left.trans (image_subset_range _ _))]
    exact hCollarOpen.inter hV'
  have hH : IsClosed H :=
    ((isCompact_univ.prod isClosed_Iic.isCompact).image hc).isClosed
  have hSubset : Wᶜ ⊆ V := by
    intro x hx
    by_contra hn
    have hm : x ∈ range (fun b ↦ c (b,0)) := hZero.symm ▸ hn
    obtain ⟨b,rfl⟩ := hm
    exact hx ⟨(b,0),⟨mem_univ b,ha⟩,rfl⟩
  have hTrim : V \ W = Wᶜ := inter_eq_right.mpr hSubset
  have hk : IsCompact K := by
    change IsCompact (p '' (V \ W))
    rw [hTrim]
    exact hA.isClosed_compl.isCompact.image hp
  have hPos (b : B) {t : I} (ht : 0 < t) : c (b,t) ∈ V := by
    by_contra hn
    obtain ⟨b',h⟩ := (hZero.symm ▸ hn : c (b,t) ∈ range (fun b ↦ c (b,0)))
    exact ht.ne' (congrArg Prod.snd (hInj h).symm)
  have hInjP : InjOn p V := fun x hx y hy h ↦ congrArg Subtype.val
    (hOpen.injective (show (fun z : V ↦ p z.val) ⟨x,hx⟩ = (fun z : V ↦ p z.val) ⟨y,hy⟩ from h))
  have hLo (b : B) {t : I} (ht : 0 < t) (hta : t < a) : p (c (b,t)) ∉ K := by
    rintro ⟨x,hx,he⟩
    have hSame := hInjP hx.1 (hPos b ht) he
    exact hx.2 (hSame.symm ▸ ⟨(b,t),⟨mem_univ b,hta⟩,rfl⟩)
  have hHi (b : B) {t : I} (ht : a < t) : c (b,t) ∉ H := by
    rintro ⟨⟨b',t'⟩,ht',h⟩
    have hEq : t' = t := congrArg Prod.snd (hInj h)
    exact ht.not_ge (hEq ▸ ht'.2)
  have hIn (b : B) : p (c (b,a)) ∈ K := by
    refine ⟨c (b,a),⟨hPos b ha,?_⟩,rfl⟩
    rintro ⟨⟨b',t⟩,ht,h⟩
    have hEq : t = a := congrArg Prod.snd (hInj h)
    exact lt_irrefl a (hEq ▸ ht.2)
  have hWO : IsOpen (p '' (V \ H)) := by
    have hRel := hH.isOpen_compl.preimage (continuous_subtype_val : Continuous ((↑) : V → X))
    convert hOpen.isOpenMap _ hRel using 1
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx.1⟩,hx.2,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,⟨x.property,hx⟩,rfl⟩
  have hHiInt : p '' (V \ H) ⊆ interior K :=
    hWO.subset_interior_iff.mpr (image_mono (sdiff_subset_sdiff_right
      (image_mono (prod_mono_right Iio_subset_Iic_self))))
  have hZFront : Z ⊆ frontier K := by
    rintro _ ⟨b,rfl⟩
    refine ⟨subset_closure (hIn b),?_⟩
    let f (t : I) := p (c (b,t))
    have hCont : Continuous f := hp.comp (hc.comp (continuous_const.prodMk continuous_id))
    have hSide : f '' Ioo (0 : I) a ⊆ Kᶜ := by
      rintro _ ⟨t,ht,rfl⟩
      exact hLo b ht.1 ht.2
    have hACl : a ∈ closure (Ioo (0 : I) a) := by
      rw [closure_Ioo ha.ne]
      exact right_mem_Icc.mpr ha.le
    have hfCl := closure_mono hSide (mem_closure_image hCont.continuousAt hACl)
    rwa [closure_compl] at hfCl
  have hFrontZ : frontier K ⊆ Z := by
    intro x hx
    have hxK : x ∈ K := hk.isClosed.closure_eq ▸ hx.1
    obtain ⟨y,hy,rfl⟩ := hxK
    have hHy : y ∈ H := by
      by_contra hn
      exact hx.2 (hHiInt ⟨y,⟨hy.1,hn⟩,rfl⟩)
    obtain ⟨⟨b,t⟩,ht,rfl⟩ := hHy
    have he : t = a := eq_of_le_of_not_lt ht.2
      (fun hlt ↦ hy.2 ⟨(b,t),⟨mem_univ b,hlt⟩,rfl⟩)
    exact ⟨b,by rw [he]⟩
  have hRegular : K ⊆ closure (interior K) := by
    intro x hx
    by_cases hi : x ∈ interior K
    · exact subset_closure hi
    obtain ⟨b,rfl⟩ := hFrontZ ⟨subset_closure hx,hi⟩
    let f (t : I) := p (c (b,t))
    have hCont : Continuous f := hp.comp (hc.comp (continuous_const.prodMk continuous_id))
    have hSide : f '' Ioo a (1 : I) ⊆ interior K := by
      rintro _ ⟨t,ht,rfl⟩
      exact hHiInt ⟨c (b,t),⟨hPos b (ha.trans ht.1),hHi b ht.1⟩,rfl⟩
    have hACl : a ∈ closure (Ioo a (1 : I)) := by
      rw [closure_Ioo ha₁.ne]
      exact left_mem_Icc.mpr ha₁.le
    exact closure_mono hSide (mem_closure_image hCont.continuousAt hACl)
  exact ⟨hk,Subset.antisymm hFrontZ hZFront,
    Subset.antisymm hRegular (closure_minimal interior_subset hk.isClosed)⟩

end LeanGeometry.Ilmanen1995
