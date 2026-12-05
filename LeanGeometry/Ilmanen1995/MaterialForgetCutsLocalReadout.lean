module

public import LeanGeometry.Ilmanen1995.MaterialCutOpenRefinement

/-! # Shore readout for locally identical material regions -/

namespace LeanGeometry.Ilmanen1995

open Filter Set Topology

namespace MaterialBankGerm

variable {M : Type*} [TopologicalSpace M] {A B : Set M} {x : M}

/-- Refinement preserves all side-set tests in both directions when the
coarser germ itself lies locally in the finer material region. -/
public theorem isOn_iff_of_refines {g : MaterialBankGerm B x} {h : MaterialBankGerm A x}
    (hRef : g.Refines h) (hB : h.IsOn B) (S : Set M) : h.IsOn S ↔ g.IsOn S := by
  refine ⟨hRef S,?_⟩
  induction g using Quotient.inductionOn with
  | _ representative =>
    rcases representative with ⟨s,⟨ι,C,i,rfl⟩⟩
    obtain ⟨j,hj,_⟩ := h.existsUnique_isOn_bank_of_refinement C.banks C.banks.mem_window hB
    change (ofBank C i).Refines h at hRef
    have hEq := (ofBank C i).eq_of_isOn_centered_bank C j (hRef _ hj)
    change (ofBank C i).IsOn S → h.IsOn S
    rw [hEq,isOn_ofBank_iff]
    intro hS
    obtain ⟨W,hWS,hWo,hxW⟩ := eventually_nhds_iff.mp hS
    exact isOn_mono ((isOn_inter_nhds_iff (hWo.mem_nhds hxW)).mpr hj)
      (fun z hz ↦ hWS z hz.2 hz.1)

end MaterialBankGerm

namespace MaterialCutOpen

variable {M : Type*} [TopologicalSpace M] {A B : Set M}

/-- When the material regions agree near the base point, forgetting cuts
preserves the complete shore readout on arbitrary physical test sets. -/
public theorem forgetCuts_isOn_iff_of_eventuallyEq (hBA : B ⊆ A)
    (hLocal : ∀ x : ↥(closure B), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily A x.val ι))
    (p : MaterialCutOpen B) (hEq : A =ᶠ[𝓝 p.project.val] B) (S : Set M) :
    (forgetCuts hBA hLocal p).side.IsOn S ↔ p.side.IsOn S := by
  apply MaterialBankGerm.isOn_iff_of_refines (forgetCuts_refines hBA hLocal p)
  obtain ⟨W,hW,hWo,hxW⟩ := eventually_nhds_iff.mp hEq
  let q := forgetCuts hBA hLocal p
  exact MaterialBankGerm.isOn_mono
    ((MaterialBankGerm.isOn_inter_nhds_iff (hWo.mem_nhds hxW)).mpr q.side.isOn_face)
    (fun z hz ↦ (iff_of_eq (hW z hz.2)).mp hz.1)

end MaterialCutOpen

end LeanGeometry.Ilmanen1995
