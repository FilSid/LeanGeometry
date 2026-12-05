module

public import LeanGeometry.Ilmanen1995.CutOpenCollarComplement
public import LeanGeometry.Ilmanen1995.InwardPushFrontier

/-! # Connected exterior through successive inward pushes -/

namespace LeanGeometry.Ilmanen1995

open Set Function Topology

variable {X : Type*} [TopologicalSpace X]

/-- Each point of the removed material is joined to the genuine old
exterior by a connected set still in the removed material. The anchor
is allowed to be an actual separate boundary visit. -/
@[expose] public def ExteriorAttached (V W : Set X) : Prop :=
  ∀ z ∈ W, ∃ C : Set X, IsConnected C ∧ z ∈ C ∧ C ⊆ W ∧ (C ∩ Vᶜ).Nonempty

/-- A local inward push both removes attached sets and supplies a path
from every original rim visit to its pushed value. At that endpoint the
path may meet the pushed image. -/
public structure InwardExteriorStep (V : Set X) extends InwardPushStep V where
  exterior_attached : ExteriorAttached V (range push)ᶜ
  rim_route : ∀ b ∉ V, ∃ C : Set X, IsConnected C ∧ b ∈ C ∧ push b ∈ C ∧
    C \ {push b} ⊆ (range push)ᶜ

namespace InwardExteriorStep

variable {V : Set X}

/-- Identity starts the finite composition with empty omitted material. -/
@[expose] public def id (V : Set X) : InwardExteriorStep V where
  toInwardPushStep := InwardPushStep.id V
  exterior_attached z h := (h ⟨z,rfl⟩).elim
  rim_route b _ := ⟨{b},isConnected_singleton,mem_singleton b,mem_singleton b,
    fun _ h ↦ (h.2 h.1).elim⟩

/-- Attaching routes persist through composition. If a later push moves
an earlier attachment point, the later local route reconnects it to
the original exterior. -/
@[expose] public def comp (g f : InwardExteriorStep V) : InwardExteriorStep V where
  toInwardPushStep := InwardPushStep.comp g.toInwardPushStep f.toInwardPushStep
  exterior_attached z hz := by
    by_cases hg : z ∈ range g.push
    · obtain ⟨w,rfl⟩ := hg
      have hw : w ∉ range f.push := fun ⟨v,hv⟩ ↦ hz ⟨v,congrArg g.push hv⟩
      obtain ⟨C,hC,hwC,hCSub,b,hbC,hbV⟩ := f.exterior_attached w hw
      obtain ⟨D,hD,hbD,hgbD,hRem⟩ := g.rim_route b hbV
      have hImg : g.push '' C ⊆ (range (g.push ∘ f.push))ᶜ := by
        rintro _ ⟨x,hx,rfl⟩ ⟨v,hv⟩
        exact hCSub hx ⟨v,g.injective_push hv⟩
      have hDS : D ⊆ (range (g.push ∘ f.push))ᶜ := by
        intro x hx
        by_cases he : x = g.push b
        · exact he.symm ▸ hImg ⟨b,hbC,rfl⟩
        · exact fun ⟨v,hv⟩ ↦ hRem ⟨hx,he⟩ ⟨f.push v,hv⟩
      refine ⟨g.push '' C ∪ D,?_,Or.inl ⟨w,hwC,rfl⟩,union_subset hImg hDS,⟨b,Or.inr hbD,hbV⟩⟩
      exact (hC.image _ g.continuous_push.continuousOn).union
        ⟨g.push b,⟨b,hbC,rfl⟩,hgbD⟩ hD
    · obtain ⟨C,hC,hzC,hSub,hHit⟩ := g.exterior_attached z hg
      exact ⟨C,hC,hzC,hSub.trans (fun _ hx ⟨v,hv⟩ ↦ hx ⟨f.push v,hv⟩),hHit⟩
  rim_route b hb := by
    obtain ⟨C,hC,hbC,hfbC,hF⟩ := f.rim_route b hb
    obtain ⟨D,hD,hbD,hgbD,hG⟩ := g.rim_route b hb
    refine ⟨g.push '' C ∪ D,?_,Or.inr hbD,Or.inl ⟨f.push b,hfbC,rfl⟩,?_⟩
    · exact (hC.image _ g.continuous_push.continuousOn).union
        ⟨g.push b,⟨b,hbC,rfl⟩,hgbD⟩ hD
    · rintro z ⟨h | h,hne⟩
      · obtain ⟨w,hw,rfl⟩ := h
        have hw' : w ≠ f.push b := fun he ↦ hne (congrArg g.push he)
        exact fun ⟨q,hq⟩ ↦ hF ⟨hw,hw'⟩ ⟨q,g.injective_push hq⟩
      · by_cases he : z = g.push b
        · have hbNe : b ≠ f.push b := fun h ↦ hne (he.trans (congrArg g.push h))
          exact fun ⟨q,hq⟩ ↦ hF ⟨hbC,hbNe⟩ ⟨q,g.injective_push (hq.trans he)⟩
        · exact fun ⟨q,hq⟩ ↦ hG ⟨h,he⟩ ⟨f.push q,hq⟩

/-- The exterior of the final projection is connected whenever all
omitted material still attaches to the genuine exterior. This works
even if projection identifies many rim visits. -/
public theorem isConnected_compl_projected_range
    {Y : Type*} [TopologicalSpace Y] {U : Set Y} (s : InwardExteriorStep V)
    {p : X → Y} (hp : Continuous p) (hpI : InjOn p V) (hImage : p '' V = U)
    (hBoundary : MapsTo p Vᶜ Uᶜ) (hEx : IsConnected Uᶜ) (hInto : range s.push ⊆ V) :
    IsConnected (range (p ∘ s.push))ᶜ := by
  classical
  let W := (range s.push)ᶜ
  let C (z : W) := Classical.choose (s.exterior_attached z.val z.property)
  have hC (z : W) : IsConnected (C z) ∧ z.val ∈ C z ∧ C z ⊆ W ∧ (C z ∩ Vᶜ).Nonempty :=
    Classical.choose_spec (s.exterior_attached z.val z.property)
  have hCover : W = ⋃ z : W, C z := by
    refine subset_antisymm ?_ (iUnion_subset fun z ↦ (hC z).2.2.1)
    exact fun z hz ↦ mem_iUnion.mpr ⟨⟨z,hz⟩,(hC ⟨z,hz⟩).2.1⟩
  have hTrim : V \ W = range s.push := by
    change V ∩ ((range s.push)ᶜ)ᶜ = range s.push
    rw [compl_compl,inter_eq_right.mpr hInto]
  rw [range_comp,← hTrim]
  apply isConnected_compl_image_trim_of_attached_fibers p hpI hImage hEx C hCover
  · exact fun z ↦ (hC z).1.image _ hp.continuousOn
  · intro z
    obtain ⟨x,hx,hxV⟩ := (hC z).2.2.2
    exact ⟨p x,hBoundary hxV,mem_image_of_mem _ hx⟩
  · exact hBoundary

end InwardExteriorStep

end LeanGeometry.Ilmanen1995
