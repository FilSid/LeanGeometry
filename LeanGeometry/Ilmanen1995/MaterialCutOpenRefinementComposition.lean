module

public import LeanGeometry.Ilmanen1995.MaterialCutOpenRefinement

/-! # Compatibility of the actual forget-cuts comparison maps -/

namespace LeanGeometry.Ilmanen1995.MaterialCutOpen

open Function Set

variable {M : Type*} [TopologicalSpace M] {A B C : Set M}

/-- Forgetting cuts in two stages and forgetting them in one stage give
the same material point and the same coarse bank. This comparison is
independent of the centered chart families used to construct each map. -/
public theorem forgetCuts_comp_apply
    (hBA : B ⊆ A) (hCB : C ⊆ B)
    (hAB : ∀ x : ↥(closure B), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily A x.val ι))
    (hBC : ∀ x : ↥(closure C), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily B x.val ι))
    (hAC : ∀ x : ↥(closure C), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily A x.val ι))
    (p : MaterialCutOpen C) :
    forgetCuts hBA hAB (forgetCuts hCB hBC p) = forgetCuts (hCB.trans hBA) hAC p := by
  let q := forgetCuts hCB hBC p
  let r := forgetCuts hBA hAB q
  let s := forgetCuts (hCB.trans hBA) hAC p
  obtain ⟨ι, ⟨P⟩⟩ := hAC p.project
  obtain ⟨g, _, hUnique⟩ :=
    p.side.existsUnique_coarse_germ P (MaterialBankGerm.isOn_mono p.side.isOn_face (hCB.trans hBA))
  have hR : p.side.Refines r.side := by
    intro W hW
    exact forgetCuts_refines hCB hBC p W (forgetCuts_refines hBA hAB q W hW)
  have hS : p.side.Refines s.side := forgetCuts_refines (hCB.trans hBA) hAC p
  have he : r.side = s.side := (hUnique _ hR).trans (hUnique _ hS).symm
  let x := inclusion (closure_mono (hCB.trans hBA)) p.project
  change MaterialCutOpen.mk x r.side = MaterialCutOpen.mk x s.side
  exact congrArg (MaterialCutOpen.mk x) he

/-- A centered fine bank lying in a specified coarse bank is carried to
that exact coarse germ. This reads the native comparison at a split
vertex without identifying other visits to the same material point. -/
public theorem forgetCuts_ofBank_of_subset
    (hBA : B ⊆ A)
    (hLocal : ∀ x : ↥(closure B), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily A x.val ι))
    (x : ↥(closure B)) {ι κ : Type}
    (P : MaterialCenteredBankFamily A x.val ι) (Q : MaterialCenteredBankFamily B x.val κ)
    (i : ι) (j : κ) (hSub : Q.banks.bank j ⊆ P.banks.bank i) :
    forgetCuts hBA hLocal ⟨x, MaterialBankGerm.ofBank Q j⟩ =
      ⟨inclusion (closure_mono hBA) x, MaterialBankGerm.ofBank P i⟩ := by
  let u : MaterialCutOpen B := ⟨x, MaterialBankGerm.ofBank Q j⟩
  have hu : u.side.IsOn (P.banks.bank i) := by
    apply MaterialBankGerm.isOn_mono _ hSub
    exact (MaterialBankGerm.isOn_ofBank_iff Q j).mpr (Filter.Eventually.of_forall fun _ h ↦ h)
  have hv : (forgetCuts hBA hLocal u).side.IsOn (P.banks.bank i) :=
    (forgetCuts_isOn_bank_iff hBA hLocal u P.banks P.banks.mem_window i).mpr hu
  have he := (forgetCuts hBA hLocal u).side.eq_of_isOn_centered_bank P i hv
  change MaterialCutOpen.mk (inclusion (closure_mono hBA) x) (forgetCuts hBA hLocal u).side = _
  exact congrArg (MaterialCutOpen.mk (inclusion (closure_mono hBA) x)) he

end LeanGeometry.Ilmanen1995.MaterialCutOpen
