module

public import LeanGeometry.Ilmanen1995.PositiveCollarBand
public import LeanGeometry.Ilmanen1995.GlobalInwardCollarFromLocalProducts
import Mathlib.Tactic.FieldSimp

/-! # The literal outer annulus of the positive collar trim -/

namespace LeanGeometry.Ilmanen1995

open Set Function Topology
open scoped unitInterval

/-- The closed annulus from the original visits to a positive trim height
has exactly the original zero section and the trim seam. Its overlap with
the retained material is the seam. The construction is in the cut-open
space, where the original visits need not have distinct planar projections. -/
public theorem collar_outer_annulus_meets_trim
    {B X : Type*} [TopologicalSpace B] [CompactSpace B] [TopologicalSpace X] [T2Space X]
    (c : B × I → X) (hC : IsClosedEmbedding c) {a : I} (ha : 0 < a) :
    let annulus (z : B × I) := c (z.1,inwardDepth a z.2)
    let K := (c '' ((univ : Set B) ×ˢ Iio a))ᶜ
    IsClosedEmbedding annulus ∧
      (∀ b, annulus (b,0) = c (b,0) ∧ annulus (b,1) = c (b,a)) ∧
      range annulus ∩ K = range (fun b ↦ c (b,a)) ∧ range annulus ∪ K = univ := by
  intro annulus K
  let D (z : B × I) : B × I := (z.1,inwardDepth a z.2)
  have hD : Continuous D := continuous_fst.prodMk
    ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  have haR : 0 < a.val := ha
  have hInj : Injective D := by
    intro z w he
    have hFst : (D z).1 = (D w).1 := congrArg (fun p : B × I ↦ p.1) he
    refine Prod.ext hFst (Subtype.ext ?_)
    have hh := congrArg (fun p : B × I ↦ p.2.val) he
    exact mul_left_cancel₀ haR.ne' hh
  have hA : IsClosedEmbedding annulus := (hC.continuous.comp hD).isClosedEmbedding (hC.injective.comp hInj)
  have hRange : range annulus = c '' ((univ : Set B) ×ˢ Iic a) := by
    ext x
    constructor
    · rintro ⟨⟨b,t⟩,rfl⟩
      exact ⟨(b,inwardDepth a t),⟨mem_univ _,mul_le_of_le_one_right a.property.1 t.property.2⟩,rfl⟩
    · rintro ⟨⟨b,t⟩,ht,rfl⟩
      have ht' : t.val ≤ a.val := ht.2
      let u : I := ⟨t.val/a.val, div_nonneg t.property.1 haR.le,(div_le_one₀ haR).mpr ht'⟩
      have h : inwardDepth a u = t := by
        apply Subtype.ext
        change a.val*(t.val/a.val) = t.val
        rw [mul_comm, div_mul_cancel₀ _ haR.ne']
      exact ⟨(b,u),congrArg (fun z ↦ c (b,z)) h⟩
  refine ⟨hA,fun b ↦ ⟨by change c (b,inwardDepth a 0) = _; rw [inwardDepth_zero],
    by change c (b,inwardDepth a 1) = _; rw [inwardDepth_one]⟩,?_,?_⟩
  · ext x
    rw [hRange]
    constructor
    · rintro ⟨⟨⟨b,t⟩,ht,rfl⟩,hK⟩
      have ht' : a ≤ t := le_of_not_gt (fun h ↦ hK ⟨(b,t),⟨mem_univ _,h⟩,rfl⟩)
      exact ⟨b,congrArg (fun z ↦ c (b,z)) (le_antisymm ht' ht.2)⟩
    · rintro ⟨b,rfl⟩
      refine ⟨⟨(b,a),⟨mem_univ _,le_rfl⟩,rfl⟩,?_⟩
      rintro ⟨⟨d,t⟩,ht,he⟩
      exact ht.2.ne (congrArg (fun z : B × I ↦ z.2.val) (hC.injective he))
  · rw [hRange]
    refine eq_univ_of_forall fun x ↦ ?_
    by_cases hx : x ∈ K
    · exact Or.inr hx
    · exact Or.inl (image_mono (prod_mono_right Iio_subset_Iic_self)
        ((not_not.mp hx) : x ∈ c '' ((univ : Set B) ×ˢ Iio a)))

end LeanGeometry.Ilmanen1995
