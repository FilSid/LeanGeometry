module

public import LeanGeometry.Ilmanen1995.PlanarCrosscutIteration
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.Connected.Clopen

/-! # The actual quotient map on complementary components of one cut -/

namespace LeanGeometry.Ilmanen1995

open Function Set Topology

variable {U : Set ℂ} {p q : ℂ}

private theorem complement_le_after_cut (U : Set ℂ) (p q : ℂ) :
    Uᶜ ⊆ (U \ segment ℝ p q)ᶜ :=
  compl_subset_compl.mpr sdiff_subset

/-- The canonical map induced by inclusion of the actual old complement
into the complement after adding the closed cut segment. -/
public noncomputable def complementComponentAfterCrosscut (U : Set ℂ) (p q : ℂ) :
    ConnectedComponents ↥Uᶜ → ConnectedComponents ↥(U \ segment ℝ p q)ᶜ :=
  fun c ↦ c.lift (fun x ↦ ConnectedComponents.mk (inclusion (complement_le_after_cut U p q) x))
    fun _x y h ↦ ConnectedComponents.coe_eq_coe'.mpr
      ((continuous_inclusion (complement_le_after_cut U p q)).image_connectedComponent_subset y
        (mem_image_of_mem _ (ConnectedComponents.coe_eq_coe'.mp (Quotient.sound h))))

/-- On an actual complement point the component map is just its label
in the larger complement. -/
@[simp] public theorem complementComponentAfterCrosscut_mk
    (x : ↥Uᶜ) :
    complementComponentAfterCrosscut U p q (ConnectedComponents.mk x) =
      ConnectedComponents.mk (⟨x.val, fun h ↦ x.property h.1⟩ : ↥(U \ segment ℝ p q)ᶜ) := by
  rfl

private theorem componentCarrier_eq_connectedComponentIn
    (C : Set ℂ) (x : C) :
    (Subtype.val : C → ℂ) '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x}) =
      connectedComponentIn C x.val := by
  rw [connectedComponents_preimage_singleton, connectedComponentIn_eq_image x.property]

/-- On the real complementary components, the proper cut joins exactly the
two old endpoint components. Every new component has an old representative
and the only non-singleton fiber consists of those two labels. -/
public theorem ProperPlanarCrosscut.complement_component_quotient
    (cut : ProperPlanarCrosscut U p q) (hU : IsOpen U)
    [Finite (ConnectedComponents ↥Uᶜ)] :
    let left := ConnectedComponents.mk (⟨p, fun h ↦ cut.left_frontier.2 (hU.interior_eq.symm ▸ h)⟩ : ↥Uᶜ)
    let right := ConnectedComponents.mk (⟨q, fun h ↦ cut.right_frontier.2 (hU.interior_eq.symm ▸ h)⟩ : ↥Uᶜ)
    let m := complementComponentAfterCrosscut U p q
    left ≠ right ∧ Surjective m ∧ ∀ a b, m a = m b ↔
      a = b ∨ (a = left ∧ b = right) ∨ (a = right ∧ b = left) := by
  classical
  intro left right m
  let C := Uᶜ
  let N := (U \ segment ℝ p q)ᶜ
  have hSub : C ⊆ N := complement_le_after_cut U p q
  let x : C := ⟨p, fun h ↦ cut.left_frontier.2 (hU.interior_eq.symm ▸ h)⟩
  let y : C := ⟨q, fun h ↦ cut.right_frontier.2 (hU.interior_eq.symm ▸ h)⟩
  let label := ConnectedComponents.mk (α := C)
  let read := inclusion hSub
  have hRead (s : C) : m (label s) = ConnectedComponents.mk (read s) := rfl
  let K (k : ConnectedComponents C) := (Subtype.val : C → ℂ) '' (label ⁻¹' {k})
  have hK (s : C) : K (label s) = connectedComponentIn C s.val :=
    componentCarrier_eq_connectedComponentIn C s
  have hMem (s : C) (k : ConnectedComponents C) : s.val ∈ K k ↔ label s = k := by
    constructor
    · rintro ⟨t,ht,he⟩
      exact (congrArg label (Subtype.ext he)).symm.trans ht
    · exact fun h ↦ ⟨s,h,rfl⟩
  have hClosed (k : ConnectedComponents C) : IsClosed (K k) := by
    obtain ⟨s,rfl⟩ := ConnectedComponents.surjective_coe k
    rw [hK, connectedComponentIn_eq_image s.property]
    exact hU.isClosed_compl.isClosedMap_subtype_val _ isClosed_connectedComponent
  have hConn (k : ConnectedComponents C) : IsConnected (K k) := by
    obtain ⟨s,rfl⟩ := ConnectedComponents.surjective_coe k
    rw [hK]
    exact isConnected_connectedComponentIn_iff.mpr s.property
  have hDis : Pairwise fun i j ↦ Disjoint (K i) (K j) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ hj
    exact hij (hs.symm.trans ((hMem s j).mp hj))
  have hUnion : (⋃ k, K k) = C := by
    ext z
    constructor
    · intro hz
      obtain ⟨_,s,_,rfl⟩ := mem_iUnion.mp hz
      exact s.property
    · intro hz
      exact mem_iUnion.mpr ⟨label ⟨z,hz⟩,⟨⟨z,hz⟩,rfl,rfl⟩⟩
  have hNe : label x ≠ label y := by
    intro he
    apply cut.different_components
    exact hK x ▸ (hMem y _).mpr he.symm
  have hInside : openSegment ℝ p q ⊆ (⋃ k, K k)ᶜ := by
    rw [hUnion]
    exact compl_compl U ▸ cut.inside
  obtain ⟨_, hMerge, hFixed⟩ := connectedComponents_merge_along_segment K hClosed hConn hDis
    hNe ((hMem x _).mpr rfl) ((hMem y _).mpr rfl) hInside
  have hDomain : (((⋃ k, K k)ᶜ) \ segment ℝ p q)ᶜ = N := by
    rw [hUnion]
    exact congrArg (fun T : Set ℂ ↦ (T \ segment ℝ p q)ᶜ) (compl_compl U)
  rw [hDomain] at hMerge hFixed
  have hNewMem (s t : ↥N) : ConnectedComponents.mk s = ConnectedComponents.mk t ↔
      s.val ∈ connectedComponentIn N t.val := by
    rw [ConnectedComponents.coe_eq_coe', connectedComponentIn_eq_image t.property]
    constructor
    · exact fun h ↦ mem_image_of_mem _ h
    · rintro ⟨w,hw,he⟩
      exact Subtype.ext he ▸ hw
  have hJoined : m left = m right := by
    change m (label x) = m (label y)
    rw [hRead,hRead]
    symm
    apply (hNewMem _ _).mpr
    change q ∈ connectedComponentIn N p
    rw [hMerge]
    exact Or.inl (Or.inr ((hMem y _).mpr rfl))
  have hOutside (k : ConnectedComponents C) (hkl : k ≠ left) (hkr : k ≠ right) (a : ConnectedComponents C)
      (ha : m a = m k) : a = k := by
    obtain ⟨s, hs⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨t, ht⟩ := ConnectedComponents.surjective_coe k
    change label s = a at hs
    change label t = k at ht
    have he : m (label s) = m (label t) := by rw [hs,ht]; exact ha
    rw [hRead,hRead] at he
    have hm := (hNewMem _ _).mp he
    change s.val ∈ connectedComponentIn N t.val at hm
    rw [hFixed (label t) (ht.symm ▸ hkl) (ht.symm ▸ hkr) _ ((hMem t _).mpr rfl)] at hm
    exact hs.symm.trans (((hMem s _).mp hm).trans ht)
  refine ⟨hNe, ?_, ?_⟩
  · intro c
    obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe c
    by_cases h : z.val ∈ C
    · exact ⟨label ⟨z.val,h⟩, (hRead _).trans (congrArg ConnectedComponents.mk (Subtype.ext rfl))⟩
    · refine ⟨left, (hRead x).trans ((hNewMem z (read x)).mpr ?_).symm⟩
      change z.val ∈ connectedComponentIn N p
      rw [hMerge]
      exact Or.inr (by_contra fun hP ↦ h (fun hOld ↦ z.property ⟨hOld,hP⟩))
  · intro a b
    constructor
    · intro he
      by_cases ha : a = left ∨ a = right
      · by_cases hb : b = left ∨ b = right
        · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
          · exact Or.inl rfl
        · exact (hb ((hOutside b (not_or.mp hb).1 (not_or.mp hb).2 a he) ▸ ha)).elim
      · exact Or.inl (hOutside a (not_or.mp ha).1 (not_or.mp ha).2 b he.symm).symm
    · rintro (rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · rfl
      · exact hJoined
      · exact hJoined.symm

/-- The labels other than the left endpoint label enumerate the actual
new components. The joined component is represented by the right label. -/
public theorem ProperPlanarCrosscut.complement_components_count
    (cut : ProperPlanarCrosscut U p q) (hU : IsOpen U)
    [Finite (ConnectedComponents ↥Uᶜ)] :
    Finite (ConnectedComponents ↥(U \ segment ℝ p q)ᶜ) ∧
      Nat.card (ConnectedComponents ↥(U \ segment ℝ p q)ᶜ) + 1 =
        Nat.card (ConnectedComponents ↥Uᶜ) := by
  classical
  let x : ↥Uᶜ := ⟨p, fun h ↦ cut.left_frontier.2 (hU.interior_eq.symm ▸ h)⟩
  let y : ↥Uᶜ := ⟨q, fun h ↦ cut.right_frontier.2 (hU.interior_eq.symm ▸ h)⟩
  let a := ConnectedComponents.mk x
  let b := ConnectedComponents.mk y
  let m := complementComponentAfterCrosscut U p q
  obtain ⟨hne, hSurj, hMatch⟩ := cut.complement_component_quotient hU
  let g := fun k : {k : ConnectedComponents ↥Uᶜ // k ≠ a} ↦ m k.val
  have hg : Bijective g := by
    constructor
    · intro i j h
      rcases (hMatch i.val j.val).mp h with he | ⟨hi,_⟩ | ⟨_,hj⟩
      · exact Subtype.ext he
      · exact (i.property hi).elim
      · exact (j.property hj).elim
    · intro z
      obtain ⟨k,hk⟩ := hSurj z
      by_cases he : k = a
      · subst k
        exact ⟨⟨b,hne.symm⟩, ((hMatch b a).mpr (Or.inr (Or.inr ⟨rfl,rfl⟩))).trans hk⟩
      · exact ⟨⟨k,he⟩,hk⟩
  let eq := Equiv.ofBijective g hg
  have hFin := Finite.of_surjective g hg.surjective
  refine ⟨hFin,?_⟩
  rw [← Nat.card_congr eq]
  let D := ConnectedComponents ↥Uᶜ
  let _ : Fintype D := Fintype.ofFinite _
  let _ : Fintype {k : D // k = a} := Fintype.ofFinite _
  let _ : Fintype {k : D // k ≠ a} := Fintype.ofFinite _
  have hPositive : 0 < Fintype.card D := Fintype.card_pos_iff.mpr ⟨a⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun k : D ↦ k = a), Fintype.card_subtype_eq]
  change Fintype.card D - 1 + 1 = Fintype.card D
  omega

end LeanGeometry.Ilmanen1995
