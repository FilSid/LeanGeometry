module

public import LeanGeometry.Ilmanen1995.CutOpenCollarPush

/-! # A cut-open space realized inside its original open domain

The realization uses the original projection only after moving boundary
points inward. The explicit boundary readout keeps the visits distinct.
-/

@[expose] public section

namespace LeanGeometry.Ilmanen1995

open Set Function Topology
open scoped unitInterval

variable {X Y B : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace B]

/-- A genuine inward collar produces a compact embedding of the whole
cut-open space. The old exterior and every deleted fiber belong to its
connected exterior. Each boundary visit maps to the pushed collar section. -/
theorem exists_compact_realization_of_inward_collar {V : Set X} {U : Set Y}
    (p : X → Y) (hp : Continuous p) (hOpen : IsOpenEmbedding (fun x : V ↦ p x.val))
    (hImage : p '' V = U) (hBoundary : MapsTo p Vᶜ Uᶜ)
    (hInt : IsConnected V) (hExt : IsConnected Uᶜ)
    (c : B × I → X) (hc : Continuous c) (hInj : Injective c)
    (hZero : range (fun b ↦ c (b,0)) = Vᶜ)
    (hCollarOpen : IsOpen (c '' ((univ : Set B) ×ˢ Iio (1 : I))))
    {a : I} (ha : 0 < a) (ha₁ : a < 1) :
    let K := p '' (V \ c '' ((univ : Set B) ×ˢ Iio a))
    IsCompact K ∧ K ⊆ U ∧ K = closure (interior K) ∧
    IsConnected (interior K) ∧ IsConnected Kᶜ ∧
    ∃ e : X ≃ₜ K,
      (∀ b, (e (c (b,0))).val = p (c (b,a))) ∧
      (fun x ↦ (e x).val) '' V = interior K ∧
      (fun x ↦ (e x).val) '' Vᶜ = frontier K := by
  intro K
  let W := c '' ((univ : Set B) ×ˢ Iio a)
  obtain ⟨hK,hFront,hRegular⟩ := collar_trim_projected_frontier p hp hOpen c hc hInj
    hZero hCollarOpen ha ha₁
  obtain ⟨f,hf,hfInj,hRead,_,hRange⟩ := exists_collar_inward_push c hc hInj hCollarOpen a ha₁
  have hV : Wᶜ ⊆ V := by
    intro x hx
    by_contra hn
    obtain ⟨b,rfl⟩ := (hZero.symm ▸ hn : x ∈ range (fun b ↦ c (b,0)))
    exact hx ⟨(b,0),⟨mem_univ b,ha⟩,rfl⟩
  have hOn : InjOn p V := fun x hx y hy he ↦ congrArg Subtype.val
    (hOpen.injective (show (fun z : V ↦ p z.val) ⟨x,hx⟩ = (fun z : V ↦ p z.val) ⟨y,hy⟩ from he))
  let q := p ∘ f
  have hQ : Continuous q := hp.comp hf
  have hQInj : Injective q :=
    fun x y he ↦ hfInj (hOn (hV (hRange ▸ mem_range_self x)) (hV (hRange ▸ mem_range_self y)) he)
  have hRangeQ : range q = K := by
    change range (p ∘ f) = p '' (V \ W)
    rw [range_comp,hRange,show V \ W = Wᶜ from inter_eq_right.mpr hV]
  have hOutside : IsConnected Kᶜ :=
    isConnected_compl_image_collar_trim p hp hOn hImage hBoundary hExt c
      (fun b ↦ hc.comp (continuous_const.prodMk continuous_id))
      (fun b h ↦ (hZero ▸ mem_range_self b) h) ha
  have hKSub : K ⊆ U := hImage ▸ image_mono sdiff_subset
  let e := (hQ.isClosedEmbedding hQInj).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hRangeQ)
  have hZeroRead (b : B) : q (c (b,0)) = p (c (b,a)) := by
    change p (f (c (b,0))) = _
    rw [hRead,collarHeight_zero]
  have hQB : q '' Vᶜ = frontier K := by
    rw [← hZero,← range_comp,hFront]
    exact congrArg range (funext hZeroRead)
  have hKI := closure_sdiff_frontier K
  rw [show closure K = K from hK.isClosed.closure_eq] at hKI
  have hQI : q '' V = interior K := calc
    _ = q '' ((univ : Set X) \ Vᶜ) := by
      congr 1
      ext x
      simp
    _ = range q \ frontier K := by rw [Set.image_sdiff hQInj,image_univ,hQB]
    _ = K \ frontier K := by rw [hRangeQ]
    _ = interior K := hKI
  exact ⟨hK,hKSub,hRegular,hQI ▸ hInt.image _ hQ.continuousOn,hOutside,e,hZeroRead,hQI,hQB⟩

end LeanGeometry.Ilmanen1995
