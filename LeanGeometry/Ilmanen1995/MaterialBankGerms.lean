module

public import LeanGeometry.Ilmanen1995.MaterialFaceLocalBanks

/-! # Actual germs of sides of a cut material face -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped Topology

/-- A local cut-face bank family at its center. Each bank reaches the center
and the banks can be restricted together to arbitrarily small open
neighborhoods without losing connectedness. -/
public structure MaterialCenteredBankFamily {M : Type*} [TopologicalSpace M]
    (A : Set M) (x : M) (ι : Type) where
  banks : MaterialFaceLocalBanks A x ι
  approaches : ∀ i, x ∈ closure (banks.bank i)
  shrink : ∀ W : Set M, IsOpen W → x ∈ W →
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∩ banks.window ∧
      ∀ i, IsConnected (V ∩ banks.bank i)

namespace MaterialCenteredBankFamily

variable {M : Type*} [TopologicalSpace M] {A : Set M} {x : M} {ι : Type}

/-- An open restriction of the whole family, obtained with connected
pieces, retains the same centered bank labels and shrinking law. -/
public def restrict (B : MaterialCenteredBankFamily A x ι) {V : Set M}
    (hV : IsOpen V) (hx : x ∈ V) (hSub : V ⊆ B.banks.window)
    (hConn : ∀ i, IsConnected (V ∩ B.banks.bank i)) :
    MaterialCenteredBankFamily A x ι := by
  refine ⟨⟨V,hV,hx,fun i ↦ V ∩ B.banks.bank i,
    fun i ↦ hV.inter (B.banks.open_bank i),hConn,?_,?_⟩,?_,?_⟩
  · intro i j hij
    exact (B.banks.disjoint_bank hij).mono inter_subset_right inter_subset_right
  · rw [← inter_iUnion, B.banks.union_bank, ← inter_assoc, inter_eq_left.mpr hSub]
  · intro i
    exact hV.inter_closure ⟨hx,B.approaches i⟩
  · intro W hW hxW
    obtain ⟨Q,hQ,hxQ,hQS,hQConn⟩ := B.shrink (W ∩ V) (hW.inter hV) ⟨hxW,hx⟩
    have hQW : Q ⊆ W ∩ V := hQS.trans inter_subset_left
    refine ⟨Q,hQ,hxQ,hQW,fun i ↦ ?_⟩
    rw [← inter_assoc, inter_eq_left.mpr (hQW.trans inter_subset_right)]
    exact hQConn i

/-- At an interior point, an arbitrarily small connected neighborhood in
the open face represents the single available side. -/
public noncomputable def ofInterior [LocallyConnectedSpace M] (hA : IsOpen A) (hx : x ∈ A) :
    MaterialCenteredBankFamily A x Unit := by
  let V := connectedComponentIn A x
  have hV : IsOpen V := hA.connectedComponentIn
  have hxV : x ∈ V := mem_connectedComponentIn hx
  have hVA : V ⊆ A := connectedComponentIn_subset _ _
  have hConn : IsConnected V := isConnected_connectedComponentIn_iff.mpr hx
  refine ⟨⟨V,hV,hxV,fun _ ↦ V,fun _ ↦ hV,fun _ ↦ hConn,?_,?_⟩,?_,?_⟩
  · intro i j hij
    exact (hij (Subsingleton.elim _ _)).elim
  · rw [iUnion_const, inter_eq_left.mpr hVA]
  · exact fun _ ↦ subset_closure hxV
  · intro W hW hxW
    let Q := connectedComponentIn (W ∩ V) x
    have hxQ := mem_connectedComponentIn (show x ∈ W ∩ V from ⟨hxW,hxV⟩)
    have hQV := connectedComponentIn_subset (W ∩ V) x
    refine ⟨Q,(hW.inter hV).connectedComponentIn,hxQ,hQV,?_⟩
    intro i
    change IsConnected (Q ∩ V)
    rw [inter_eq_left.mpr (hQV.trans inter_subset_right)]
    exact isConnected_connectedComponentIn_iff.mpr ⟨hxW,hxV⟩

/-- Given any smaller open neighborhood one can use the same bank labels
on a centered family whose actual window lies in that neighborhood. -/
public theorem exists_restrict (B : MaterialCenteredBankFamily A x ι)
    {W : Set M} (hW : IsOpen W) (hx : x ∈ W) :
    ∃ B' : MaterialCenteredBankFamily A x ι,
      B'.banks.window ⊆ W ∩ B.banks.window ∧
      ∀ i, B'.banks.bank i = B'.banks.window ∩ B.banks.bank i := by
  obtain ⟨V,hV,hxV,hSub,hConn⟩ := B.shrink W hW hx
  exact ⟨B.restrict hV hxV (hSub.trans inter_subset_right) hConn,hSub,fun _ ↦ rfl⟩

end MaterialCenteredBankFamily

/-- Sets occurring as actual centered banks, with a chosen material point
kept fixed. The representative is the set of open points itself. -/
@[expose] public def MaterialBankGermRepresentative {M : Type*} [TopologicalSpace M]
    (A : Set M) (x : M) :=
  {s : Set M // ∃ (ι : Type) (B : MaterialCenteredBankFamily A x ι) (i : ι), s = B.banks.bank i}

/-- Two representatives describe the same side exactly when their actual
open points agree on a sufficiently small common neighborhood. -/
@[expose] public def materialBankGermSetoid {M : Type*} [TopologicalSpace M]
    (A : Set M) (x : M) : Setoid (MaterialBankGermRepresentative A x) where
  r s t := s.val =ᶠ[𝓝 x] t.val
  iseqv := ⟨fun _ ↦ Filter.Eventually.of_forall (fun _ ↦ Iff.rfl),fun h ↦ h.symm,fun h k ↦ h.trans k⟩

/-- The side germs of the actual cut face at a material point. -/
@[expose] public def MaterialBankGerm {M : Type*} [TopologicalSpace M]
    (A : Set M) (x : M) := Quotient (materialBankGermSetoid A x)

namespace MaterialBankGerm

variable {M : Type*} [TopologicalSpace M] {A : Set M} {x : M} {ι : Type}

@[expose] public def ofBank (B : MaterialCenteredBankFamily A x ι) (i : ι) : MaterialBankGerm A x :=
  Quotient.mk _ ⟨B.banks.bank i,ι,B,i,rfl⟩

/-- The open points of the germ are eventually contained in `s`. The
definition is invariant under replacing a bank by its germ. -/
@[expose] public def IsOn (g : MaterialBankGerm A x) (s : Set M) : Prop :=
  Quotient.liftOn g
    (fun r ↦ ∀ᶠ z in 𝓝 x, z ∈ r.val → z ∈ s)
    (by
      intro r t h
      change r.val =ᶠ[𝓝 x] t.val at h
      apply propext
      constructor <;> intro hOn
      · filter_upwards [h,hOn] with z hz hzOn
        exact fun htz ↦ hzOn (hz.mpr htz)
      · filter_upwards [h,hOn] with z hz hzOn
        exact fun hrz ↦ hzOn (hz.mp hrz))

@[simp] public theorem isOn_ofBank_iff (B : MaterialCenteredBankFamily A x ι) (i : ι) {s : Set M} :
    (ofBank B i).IsOn s ↔ ∀ᶠ z in 𝓝 x, z ∈ B.banks.bank i → z ∈ s := Iff.rfl

public theorem isOn_mono {g : MaterialBankGerm A x} {s t : Set M} (h : g.IsOn s)
    (hst : s ⊆ t) : g.IsOn t := by
  induction g using Quotient.inductionOn with
  | _ r => exact h.mono fun _ hz hR ↦ hst (hz hR)

public theorem isOn_inter_iff {g : MaterialBankGerm A x} {s t : Set M} :
    g.IsOn (s ∩ t) ↔ g.IsOn s ∧ g.IsOn t := by
  constructor
  · exact fun h ↦ ⟨isOn_mono h inter_subset_left,isOn_mono h inter_subset_right⟩
  · induction g using Quotient.inductionOn with
    | _ r =>
      rintro ⟨hs,ht⟩
      exact (hs.and ht).mono (fun _ h hr ↦ ⟨h.1 hr,h.2 hr⟩)

private theorem representative_approaches (r : MaterialBankGermRepresentative A x) :
    x ∈ closure r.val := by
  obtain ⟨ι,B,i,h⟩ := r.property
  exact h.symm ▸ B.approaches i

public theorem mem_closure_of_isOn {g : MaterialBankGerm A x} {s : Set M}
    (hs : g.IsOn s) : x ∈ closure s := by
  induction g using Quotient.inductionOn with
  | _ r =>
    exact ((mem_closure_iff_frequently.mp (representative_approaches r)).mp
      (show ∀ᶠ z in 𝓝 x, z ∈ r.val → z ∈ s from hs)).mem_closure

public theorem not_isOn_empty (g : MaterialBankGerm A x) : ¬g.IsOn ∅ := by
  intro h
  simpa using mem_closure_of_isOn h

public theorem isOn_face (g : MaterialBankGerm A x) : g.IsOn A := by
  induction g using Quotient.inductionOn with
  | _ r =>
    rcases r.property with ⟨ι,B,i,h⟩
    have hSub : B.banks.bank i ⊆ A :=
      (subset_iUnion B.banks.bank i).trans (B.banks.union_bank.symm ▸ inter_subset_right)
    exact Filter.Eventually.of_forall (fun _ hz ↦ hSub (h ▸ hz))

/-- Restricting an actual side to a neighborhood does not change what its
open points eventually satisfy. -/
public theorem isOn_inter_nhds_iff {g : MaterialBankGerm A x} {s W : Set M} (hW : W ∈ 𝓝 x) :
    g.IsOn (s ∩ W) ↔ g.IsOn s := by
  refine ⟨fun h ↦ isOn_mono h inter_subset_left,fun hs ↦ isOn_inter_iff.mpr ⟨hs,?_⟩⟩
  induction g using Quotient.inductionOn with
  | _ r => exact (show ∀ᶠ z in 𝓝 x, z ∈ W from hW).mono (fun _ hz _ ↦ hz)

/-- A germ determines exactly one bank of any actual partition whose
window contains its base point, even when the partition is centered at
a different point. The proof shrinks the germ's representative to a
connected actual piece within the common window. -/
public theorem existsUnique_isOn_bank (g : MaterialBankGerm A x) {y : M} {J : Type*}
    (B : MaterialFaceLocalBanks A y J) (hx : x ∈ B.window) :
    ∃! j : J, g.IsOn (B.bank j) := by
  have hUniq {i j : J} (hi : g.IsOn (B.bank i)) (hj : g.IsOn (B.bank j)) : i = j := by
    by_contra hn
    exact g.not_isOn_empty (isOn_mono (isOn_inter_iff.mpr ⟨hi,hj⟩)
      (disjoint_iff_inter_eq_empty.mp (B.disjoint_bank hn)).subset)
  suffices ∃ j : J, g.IsOn (B.bank j) by
    obtain ⟨j,hj⟩ := this
    exact ⟨j,hj,fun i hi ↦ hUniq hi hj⟩
  induction g using Quotient.inductionOn with
  | _ r =>
    rcases r.property with ⟨ι,C,i,hi⟩
    obtain ⟨V,hV,hxV,hVS,hConn⟩ := C.shrink B.window B.isOpen_window hx
    have hSub : V ∩ C.banks.bank i ⊆ B.window ∩ A := by
      refine inter_subset_inter (hVS.trans inter_subset_left) ?_
      exact (subset_iUnion C.banks.bank i).trans (C.banks.union_bank.symm ▸ inter_subset_right)
    obtain ⟨z,hz⟩ := (hConn i).nonempty
    obtain ⟨j,hj⟩ := mem_iUnion.mp (B.union_bank.symm ▸ hSub hz)
    have hBank := (hConn i).isPreconnected.subset_connectedComponentIn hz hSub
    rw [B.connectedComponentIn_window_eq_bank j hj] at hBank
    refine ⟨j,?_⟩
    show ∀ᶠ z in 𝓝 x, z ∈ r.val → z ∈ B.bank j
    filter_upwards [hV.mem_nhds hxV] with w hw hR
    exact hBank ⟨hw,hi ▸ hR⟩

/-- For centered banks the unique bank readout also determines the whole
germ. This is the cross-chart identification, using shrinking in both
charts and the actual disjointness of the banks. -/
public theorem eq_of_isOn_centered_bank (g : MaterialBankGerm A x)
    (B : MaterialCenteredBankFamily A x ι) (i : ι) (hi : g.IsOn (B.banks.bank i)) :
    g = ofBank B i := by
  induction g using Quotient.inductionOn with
  | _ r =>
    rcases r with ⟨s,⟨J,C,j,rfl⟩⟩
    have hi' : (ofBank C j).IsOn (B.banks.bank i) := hi
    obtain ⟨k,hk,_⟩ := (ofBank B i).existsUnique_isOn_bank C.banks C.banks.mem_window
    have hj : (ofBank C j).IsOn (C.banks.bank j) := by
      rw [isOn_ofBank_iff]
      exact Filter.Eventually.of_forall fun _ h ↦ h
    have hj' : (ofBank C j).IsOn (C.banks.bank k) := by
      rw [isOn_ofBank_iff] at hi' hk ⊢
      filter_upwards [hi',hk] with z h₁ h₂ h
      exact h₂ (h₁ h)
    obtain ⟨l,_,hl⟩ := (ofBank C j).existsUnique_isOn_bank C.banks C.banks.mem_window
    have hkj : k = j := (hl k hj').trans (hl j hj).symm
    subst k
    apply Quotient.sound
    change C.banks.bank j =ᶠ[𝓝 x] B.banks.bank i
    rw [isOn_ofBank_iff] at hi' hk
    filter_upwards [hi',hk] with z hz₁ hz₂
    exact ⟨hz₁,hz₂⟩

/-- Equality of side germs is exactly equality of their actual open
material points in one sufficiently small common open window. -/
public theorem ofBank_eq_iff_exists_open_inter_eq {J : Type}
    (B : MaterialCenteredBankFamily A x ι) (C : MaterialCenteredBankFamily A x J)
    (i : ι) (j : J) :
    ofBank B i = ofBank C j ↔ ∃ W : Set M, IsOpen W ∧ x ∈ W ∧
      W ⊆ B.banks.window ∩ C.banks.window ∧ W ∩ B.banks.bank i = W ∩ C.banks.bank j := by
  constructor
  · intro h
    have hEv : B.banks.bank i =ᶠ[𝓝 x] C.banks.bank j := Quotient.exact h
    obtain ⟨W,hAgree,hW,hxW⟩ := eventually_nhds_iff.mp hEv
    let V := W ∩ (B.banks.window ∩ C.banks.window)
    refine ⟨V,hW.inter (B.banks.isOpen_window.inter C.banks.isOpen_window),
      ⟨hxW,B.banks.mem_window,C.banks.mem_window⟩,inter_subset_right,?_⟩
    ext z
    exact and_congr_right (fun hz : z ∈ V ↦ hAgree z hz.1)
  · rintro ⟨W,hW,hxW,_,hEq⟩
    apply Quotient.sound
    change B.banks.bank i =ᶠ[𝓝 x] C.banks.bank j
    filter_upwards [hW.mem_nhds hxW] with z hz
    exact ⟨fun hb ↦ (hEq ▸ (show z ∈ W ∩ B.banks.bank i from ⟨hz,hb⟩)).2,
      fun hc ↦ (hEq.symm ▸ (show z ∈ W ∩ C.banks.bank j from ⟨hz,hc⟩)).2⟩

/-- Every centered family gives exactly the intrinsic side germs. In
particular closure contact of two banks does not identify them. -/
@[expose] public noncomputable def equivBank (B : MaterialCenteredBankFamily A x ι) :
    ι ≃ MaterialBankGerm A x :=
  Equiv.ofBijective (ofBank B) <| by
    constructor
    · intro i j h
      obtain ⟨k,_,hk⟩ := (ofBank B i).existsUnique_isOn_bank B.banks B.banks.mem_window
      have hOn (l : ι) : (ofBank B l).IsOn (B.banks.bank l) :=
        (isOn_ofBank_iff B l).mpr (Filter.Eventually.of_forall fun _ h ↦ h)
      exact (hk i (hOn i)).trans (hk j (h.symm ▸ hOn j)).symm
    · intro g
      obtain ⟨i,hi,_⟩ := g.existsUnique_isOn_bank B.banks B.banks.mem_window
      exact ⟨i,(g.eq_of_isOn_centered_bank B i hi).symm⟩

@[simp] public theorem equivBank_apply (B : MaterialCenteredBankFamily A x ι) (i : ι) :
    equivBank B i = ofBank B i := rfl

/-- The two local label sets at the same physical point correspond
bijectively, with eventual equality of the actual material subsets. -/
public noncomputable def equivBetweenBanks {J : Type}
    (B : MaterialCenteredBankFamily A x ι) (C : MaterialCenteredBankFamily A x J) : ι ≃ J :=
  (equivBank B).trans (equivBank C).symm

public theorem eventuallyEq_equivBetweenBanks {J : Type}
    (B : MaterialCenteredBankFamily A x ι) (C : MaterialCenteredBankFamily A x J) (i : ι) :
    B.banks.bank i =ᶠ[𝓝 x] C.banks.bank (equivBetweenBanks B C i) := by
  have h : ofBank B i = ofBank C (equivBetweenBanks B C i) :=
    ((equivBank C).apply_symm_apply ((equivBank B) i)).symm
  exact Quotient.exact h

end MaterialBankGerm

end LeanGeometry.Ilmanen1995
