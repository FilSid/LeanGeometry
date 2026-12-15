module

public import LeanGeometry.Ilmanen1995.RegularAnnularCuts

/-! # Countable separation of compact portions of proper cuts -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology

namespace ProperImmersedSurfaceSlice

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {E : Type*} [MetricSpace E] [ProperSpace E] {F : X → E} {p : E} {r : ℝ}

open TopologicalSpace

private def basisPatch (s : Finset (countableBasis X)) : Set X :=
  ⋃ i ∈ s, (i : Set X)

omit [T2Space X] in
private theorem open_basisPatch (s : Finset (countableBasis X)) : IsOpen (basisPatch s) :=
  isOpen_biUnion fun i _ ↦ isOpen_of_mem_countableBasis i.property

omit [T2Space X] in
private theorem exists_basisPatch {A U : Set X} (ha : IsCompact A) (hu : IsOpen U) (he : A ⊆ U) :
    ∃ s : Finset (countableBasis X), A ⊆ basisPatch s ∧ basisPatch s ⊆ U := by
  classical
  choose B hB hb hi using fun a : A ↦ (isBasis_countableBasis X).mem_nhds_iff.mp
    (hu.mem_nhds (he a.property))
  obtain ⟨t,ht⟩ := ha.elim_finite_subcover B (fun x ↦ isOpen_of_mem_countableBasis (hB x))
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,hb ⟨x,hx⟩⟩)
  let b : A → countableBasis X := fun x ↦ ⟨B x,hB x⟩
  refine ⟨t.image b,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,h⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion₂.mpr ⟨b y,Finset.mem_image_of_mem b hy,h⟩
  intro x hx
  obtain ⟨v,hv,h⟩ := mem_iUnion₂.mp hx
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hv
  exact hi z h

omit [SecondCountableTopology X] [T2Space X] in
private theorem thickening_of_cut (hf : IsProperMap F) {G : Set X} (hg : IsOpen G)
    (he : F ⁻¹' Metric.closedBall p r ⊆ G) (hr : r < 2) :
    ∃ t : ℚ, r < (t:ℝ) ∧ (t:ℝ) < 2 ∧ F ⁻¹' Metric.closedBall p t ⊆ G := by
  let ρ := dist p ∘ F
  have hp : IsProperMap ρ := (isProperMap_dist p).comp hf
  have hn : r ∉ ρ '' Gᶜ := by
    rintro ⟨x,hx,hy⟩
    exact hx (he (Metric.mem_closedBall.mpr ((dist_comm _ _).trans_le hy.le)))
  have ho := (hp.isClosedMap _ hg.isClosed_compl).isOpen_compl
  obtain ⟨d,hd,hi⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hn)
  obtain ⟨t,h₁,h₂⟩ := exists_rat_btwn (lt_min hr (lt_add_of_pos_right _ hd))
  refine ⟨t,h₁,(lt_min_iff.mp h₂).1,?_⟩
  intro x hx
  have h : ρ x ≤ (t:ℝ) := (dist_comm _ _).trans_le (Metric.mem_closedBall.mp hx)
  rcases le_total (ρ x) r with hl|hl
  · exact he (Metric.mem_closedBall.mpr ((dist_comm _ _).trans_le hl))
  by_contra hx'
  have hρ : ρ x ∈ Metric.ball r d := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith only [h,(lt_min_iff.mp h₂).2]
  exact hi hρ ⟨x,hx',rfl⟩

private theorem patch_of_compact_split (hf : IsProperMap F) (hr : r < 2)
    {A Z : Set X} (ha : IsCompact A) (hz : IsCompact Z) (hd : Disjoint A Z)
    (he : F ⁻¹' Metric.closedBall p r = A ∪ Z) :
    ∃ (s : Finset (countableBasis X)) (t : ℚ),
      r < (t:ℝ) ∧ (t:ℝ) < 2 ∧ IsCompact (basisPatch s ∩ F ⁻¹' Metric.closedBall p t) ∧
      A ⊆ basisPatch s ∧ Disjoint (basisPatch s) Z := by
  obtain ⟨U,V,hu,hv,hau,hzv,hdis⟩ := SeparatedNhds.of_isCompact_isCompact ha hz hd
  obtain ⟨s,has,hsu⟩ := exists_basisPatch ha hu hau
  obtain ⟨t,ht,ht',h⟩ := thickening_of_cut hf ((open_basisPatch s).union hv)
    (he ▸ union_subset_union has hzv : F ⁻¹' Metric.closedBall p r ⊆ basisPatch s ∪ V) hr
  refine ⟨s,t,ht,ht',?_,has,hdis.mono hsu hzv⟩
  have hEq : basisPatch s ∩ F ⁻¹' Metric.closedBall p t = Vᶜ ∩ F ⁻¹' Metric.closedBall p t := by
    apply Subset.antisymm
    · exact inter_subset_inter_left _ (fun _ hx hy ↦ disjoint_left.mp hdis (hsu hx) hy)
    rintro x ⟨hx,hx'⟩
    exact ⟨(h hx').resolve_right hx,hx'⟩
  rw [hEq]
  exact (hf.isCompact_preimage (isCompact_closedBall _ _)).inter_left hv.isClosed_compl

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
