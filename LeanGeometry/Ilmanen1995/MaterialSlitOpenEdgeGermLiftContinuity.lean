module

public import LeanGeometry.Ilmanen1995.MaterialSlitOpenEdgeGermLift
public import LeanGeometry.Ilmanen1995.MaterialCutOpenTopology

/-! # Continuous signed lifts of actual open refined slit edges -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open Filter Set Topology
open scoped Topology

variable {M ι : Type*} [TopologicalSpace M] [Finite ι] {U V : Set M}
  [Finite (ConnectedComponents ↥U)] (F : MaterialFaceSlitFamily U) (α : ι → ℝ → M)
  {n : ι ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p) (hU : IsOpen U)
  (hOutside : ∀ i, Disjoint (α i '' Icc (0 : ℝ) 1) U)
  (f : ConnectedComponents ↥U) (d : F.RefinedSlitIndex (n := n) f)

local notation "Edge" => {x // x ∈ F.refinedSlitOpenEdge α p f d}
local notation "A" => MaterialFaceSlitFamily.finalFace F f
local notation "Sign" => MaterialFaceSlitFamily.refinedSlitSignedSide F α p f d

/-- The two fixed orientation signs classify all side germs of an
actual refined edge point. -/
public noncomputable def refinedSlitGermEquiv (x : Edge) : Bool ≃ MaterialBankGerm A x.val :=
  MaterialBankGerm.equivBank (Classical.choose
    (F.exists_centered_banks_on_refinedSlitOpenEdge α p f data hU hOutside d x.property))

/-- A signed germ is eventually on precisely the sets that contain
the corresponding fixed sign in a neighborhood of its base point. -/
public theorem refinedSlitGermEquiv_isOn_iff (x : Edge) (b : Bool) (S : Set M) :
    (F.refinedSlitGermEquiv α data hU hOutside f d x b).IsOn S ↔
      ∀ᶠ y in 𝓝 x.val, y ∈ Sign b → y ∈ S := by
  let P := F.exists_centered_banks_on_refinedSlitOpenEdge α p f data hU hOutside d x.property
  let B := Classical.choose P
  have h := Classical.choose_spec P b
  change (MaterialBankGerm.equivBank B b).IsOn S ↔ _
  rw [MaterialBankGerm.equivBank_apply, MaterialBankGerm.isOn_ofBank_iff]
  change (∀ᶠ y in 𝓝 x.val, y ∈ B.banks.bank b → y ∈ S) ↔ _
  rw [show B.banks.bank b = B.banks.window ∩ Sign b from h]
  constructor
  · intro hs
    filter_upwards [hs,B.banks.isOpen_window.mem_nhds B.banks.mem_window] with y hy hyW hySign
    exact hy ⟨hyW,hySign⟩
  · exact fun hEv ↦ hEv.mono fun _ hy hys ↦ hy hys.2

/-- The fixed sign is an intrinsic characterization, independent of the
chosen local chart window used for the centered family. -/
public theorem refinedSlitGermEquiv_eq_iff_isOn (x : Edge) (b : Bool)
    (g : MaterialBankGerm A x.val) :
    F.refinedSlitGermEquiv α data hU hOutside f d x b = g ↔ g.IsOn (Sign b) := by
  have hOn (q : Bool) :
      (F.refinedSlitGermEquiv α data hU hOutside f d x q).IsOn (Sign q) :=
    (F.refinedSlitGermEquiv_isOn_iff α data hU hOutside f d x q _).mpr
      (Eventually.of_forall fun _ h ↦ h)
  constructor
  · intro he
    exact he ▸ hOn b
  · intro hg
    let E := F.refinedSlitGermEquiv α data hU hOutside f d x
    obtain ⟨q,rfl⟩ := E.surjective g
    have hq : q = b := by
      by_contra heq
      have hDis : Disjoint (Sign q) (Sign b) := by
        have h := F.disjoint_refinedSlitSignedSide α p f d
        cases q <;> cases b
        · exact (heq rfl).elim
        · exact h
        · exact h.symm
        · exact (heq rfl).elim
      exact (E q).not_isOn_empty (MaterialBankGerm.isOn_mono
        (MaterialBankGerm.isOn_inter_iff.mpr ⟨hOn q,hg⟩)
        (disjoint_iff_inter_eq_empty.mp hDis).subset)
    subst q
    rfl

/-- Along the actual open refined edge, eventual containment on either
fixed side is open in the edge topology, for every material set. -/
public theorem isOpen_refinedSlitGermEquiv_isOn (b : Bool) (S : Set M) :
    IsOpen {x : Edge | (F.refinedSlitGermEquiv α data hU hOutside f d x b).IsOn S} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨W,hSub,hW,hxW⟩ := eventually_nhds_iff.mp
    ((F.refinedSlitGermEquiv_isOn_iff α data hU hOutside f d x b S).mp hx)
  refine mem_of_superset ((hW.preimage continuous_subtype_val).mem_nhds hxW) ?_
  intro y hy
  have hWn : ∀ᶠ z in 𝓝 y.val, z ∈ W := hW.mem_nhds hy
  exact (F.refinedSlitGermEquiv_isOn_iff α data hU hOutside f d y b S).mpr
    (hWn.mono fun z hz ↦ hSub z hz)

/-- The signed lift over the physical open refined edge in the cut-open
material face. -/
@[expose] public noncomputable def refinedSlitOpenEdgeLift (b : Bool) (x : Edge) :
    MaterialCutOpen A :=
  let g := F.refinedSlitGermEquiv α data hU hOutside f d x b
  ⟨⟨x.val,g.mem_closure_of_isOn g.isOn_face⟩,g⟩

@[simp] public theorem refinedSlitOpenEdgeLift_project (b : Bool) (x : Edge) :
    (F.refinedSlitOpenEdgeLift α data hU hOutside f d b x).project.val = x.val := rfl

/-- Both signed sections on the actual open refined edge are continuous
in the cut-open material topology. -/
public theorem continuous_refinedSlitOpenEdgeLift (b : Bool) :
    Continuous (F.refinedSlitOpenEdgeLift α data hU hOutside f d b) := by
  rw [continuous_def]
  intro S hS
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨W,T,hW,_,⟨hxW,hOn⟩,hSub⟩ := MaterialCutOpen.isOpen_iff_lifts.mp hS _ hx
  have hN := ((hW.preimage continuous_subtype_val).inter
    (F.isOpen_refinedSlitGermEquiv_isOn α data hU hOutside f d b T)).mem_nhds
      (show x.val ∈ W ∧ (F.refinedSlitGermEquiv α data hU hOutside f d x b).IsOn T from ⟨hxW,hOn⟩)
  exact mem_of_superset hN fun y hy ↦ hSub ⟨hy.1,hy.2⟩

include data hU hOutside in
/-- Both lifted sections lie over the actual physical frontier of the
final face. The refined open subedge inherits its original slit path. -/
public theorem refinedSlitOpenEdge_subset_frontier :
    F.refinedSlitOpenEdge α p f d ⊆ frontier (F.finalFace f) := by
  intro x hx
  let E := F.refinedSlitGermEquiv α data hU hOutside f d ⟨x,hx⟩
  refine ⟨(E false).mem_closure_of_isOn (E false).isOn_face,fun hm ↦ ?_⟩
  have hNot : x ∉ F.finalFace f := by
    obtain ⟨t,ht,htx⟩ := hx
    let i : ι ⊕ F.Cut := Sum.inr ⟨f,d.1⟩
    have hL : 0 ≤ p i d.2.castSucc :=
      (data.ordered i).2.2.1 ▸ (data.ordered i).2.1.monotone (Fin.zero_le _)
    have hR : p i d.2.succ ≤ 1 :=
      (data.ordered i).2.2.2 ▸ (data.ordered i).2.1.monotone (Fin.le_last _)
    intro hFinal
    exact hFinal.2 (mem_iUnion.mpr ⟨d.1,t,⟨hL.trans ht.1.le,ht.2.le.trans hR⟩,htx⟩)
  exact hNot (interior_subset hm)

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily
