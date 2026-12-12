module

public import LeanGeometry.Ilmanen1995.MaterialCutOpenTopology

/-! # Original material face in its cut-open space -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped Topology

namespace MaterialCutOpen

variable {M : Type*} [TopologicalSpace M] [LocallyConnectedSpace M] {A : Set M}

private theorem mem_unit_interior_bank (hA : IsOpen A) {x : M} (hx : x ∈ A) :
    x ∈ (MaterialCenteredBankFamily.ofInterior hA hx).banks.bank () := by
  let B := MaterialCenteredBankFamily.ofInterior hA hx
  have h : x ∈ ⋃ i, B.banks.bank i := B.banks.union_bank.symm ▸ ⟨B.banks.mem_window, hx⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  cases i
  exact hi

private theorem side_eq_at_interior (hA : IsOpen A) {x : M} (hx : x ∈ A)
    (g : MaterialBankGerm A x) : g = MaterialBankGerm.ofBank (MaterialCenteredBankFamily.ofInterior hA hx) () := by
  let B := MaterialCenteredBankFamily.ofInterior hA hx
  obtain ⟨i, hi, _⟩ := g.existsUnique_isOn_bank B.banks B.banks.mem_window
  cases i
  exact g.eq_of_isOn_centered_bank B () hi

/-- An original material point reads as its unique interior side. -/
@[expose] public noncomputable def ofInterior (hA : IsOpen A) (x : A) : MaterialCutOpen A :=
  ⟨⟨x.val, subset_closure x.property⟩,
    MaterialBankGerm.ofBank (MaterialCenteredBankFamily.ofInterior hA x.property) ()⟩

/-- The inclusion keeps the original physical point. -/
@[simp] public theorem project_ofInterior (hA : IsOpen A) (x : A) :
    (ofInterior hA x).project.val = x.val := rfl

/-- A lifted open set reads on the original interior as the intersection
of the two open sets in its physical description. -/
public theorem ofInterior_mem_lift_iff (hA : IsOpen A) {x : A} {W S : Set M}
    (hS : IsOpen S) :
    ofInterior hA x ∈ lift W S ↔ x.val ∈ W ∩ S := by
  change x.val ∈ W ∧ (MaterialBankGerm.ofBank (MaterialCenteredBankFamily.ofInterior hA x.property) ()).IsOn S ↔ _
  rw [MaterialBankGerm.isOn_ofBank_iff]
  constructor
  · rintro ⟨hxW, hxS⟩
    exact ⟨hxW, hxS.self_of_nhds (mem_unit_interior_bank hA x.property)⟩
  · intro hx
    have hEventually : ∀ᶠ z in 𝓝 x.val, z ∈ S := hS.mem_nhds hx.2
    exact ⟨hx.1, hEventually.mono (fun _ hy _ ↦ hy)⟩

/-- The points above the original open face are exactly the image of its
inclusion. Boundary sides do not enter this equality. -/
public theorem range_ofInterior (hA : IsOpen A) :
    range (ofInterior hA) = {p : MaterialCutOpen A | p.project.val ∈ A} := by
  refine subset_antisymm (fun _ ⟨x, hx⟩ ↦ hx ▸ x.property) ?_
  rintro ⟨⟨x, hxC⟩, g⟩ hx
  refine ⟨⟨x, hx⟩, ?_⟩
  exact congrArg (MaterialCutOpen.mk ⟨x, hxC⟩) (side_eq_at_interior hA hx g).symm

/-- The image of any subset of the original face is the entire inverse image
of its physical carrier under the cut-open projection. -/
public theorem ofInterior_image_eq_preimage (hA : IsOpen A) (U : Set A) :
    ofInterior hA '' U = {p : MaterialCutOpen A | p.project.val ∈ Subtype.val '' U} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, hp⟩
    have hpA : p ∈ range (ofInterior hA) := by
      rw [range_ofInterior hA]
      change p.project.val ∈ A
      exact hp ▸ x.property
    obtain ⟨y, hy⟩ := hpA
    have hyx : y = x := Subtype.ext ((congrArg (fun p : MaterialCutOpen A ↦ p.project.val) hy).trans hp.symm)
    exact ⟨y, hyx.symm ▸ hx, hy⟩

/-- The original face embeds as an open subspace of the cut-open space. -/
public theorem isOpenEmbedding_ofInterior (hA : IsOpen A) :
    IsOpenEmbedding (ofInterior hA) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · rw [continuous_def]
    intro U hU
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨W, S, hW, hS, hxL, hLU⟩ := isOpen_iff_lifts.mp hU _ hx
    have hL : x.val ∈ W ∩ S := (ofInterior_mem_lift_iff hA hS).mp hxL
    exact mem_of_superset (((hW.inter hS).preimage continuous_subtype_val).mem_nhds hL)
      (fun y hy ↦ hLU ((ofInterior_mem_lift_iff hA hS).mpr hy))
  · intro x y hxy
    exact Subtype.ext (congrArg (fun p : MaterialCutOpen A ↦ p.project.val) hxy)
  · intro U hU
    rw [ofInterior_image_eq_preimage hA U]
    exact (hA.isOpenMap_subtype_val _ hU).preimage (continuous_subtype_val.comp (continuous_project (A := A)))

/-- Every lifted neighborhood meets the original face, including at points
where multiple boundary sides project to the same physical point. -/
public theorem denseRange_ofInterior (hA : IsOpen A) :
    DenseRange (ofInterior hA) := by
  intro p
  apply mem_closure_iff.mpr
  intro U hU hpU
  obtain ⟨W, S, hW, hS, hpL, hLU⟩ := isOpen_iff_lifts.mp hU p hpU
  have hClose : p.project.val ∈ closure (A ∩ S) :=
    MaterialBankGerm.mem_closure_of_isOn
      (MaterialBankGerm.isOn_inter_iff.mpr ⟨p.side.isOn_face, hpL.2⟩)
  obtain ⟨z, hzW, hzAS⟩ := mem_closure_iff.mp hClose W hW hpL.1
  let y : A := ⟨z, hzAS.1⟩
  exact ⟨ofInterior hA y, hLU ((ofInterior_mem_lift_iff hA hS).mpr ⟨hzW, hzAS.2⟩), mem_range_self y⟩

/-- The open image is homeomorphic to the original face through the
physical projection. -/
public noncomputable def interiorHomeomorph (hA : IsOpen A) :
    A ≃ₜ {p : MaterialCutOpen A // p.project.val ∈ A} where
  toFun x := ⟨ofInterior hA x, x.property⟩
  invFun p := ⟨p.val.project.val, p.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv p := by
    obtain ⟨x, hx⟩ : p.val ∈ range (ofInterior hA) := (range_ofInterior hA).symm ▸ p.property
    have hEq : x = ⟨p.val.project.val, p.property⟩ :=
      Subtype.ext (congrArg (fun q : MaterialCutOpen A ↦ q.project.val) hx)
    apply Subtype.ext
    change ofInterior hA ⟨p.val.project.val, p.property⟩ = p.val
    rw [← hEq]
    exact hx
  continuous_toFun := (isOpenEmbedding_ofInterior hA).continuous.subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp (continuous_project.comp continuous_subtype_val)).subtype_mk _

/-- Cutting open a connected material face preserves connectedness when
its distinct boundary occurrences are retained. -/
public theorem connectedSpace_of_connected_face (hA : IsOpen A) [ConnectedSpace A] :
    ConnectedSpace (MaterialCutOpen A) := by
  rw [connectedSpace_iff_univ, ← (denseRange_ofInterior hA).closure_range]
  exact (isConnected_range (isOpenEmbedding_ofInterior hA).continuous).closure

end MaterialCutOpen

end LeanGeometry.Ilmanen1995
