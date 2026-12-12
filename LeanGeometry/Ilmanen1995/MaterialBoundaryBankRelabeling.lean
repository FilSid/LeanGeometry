module

public import LeanGeometry.Ilmanen1995.MaterialBoundaryOccurrenceHomeomorph

/-! # Comparing actual centered banks with a boundary fiber -/

namespace LeanGeometry.Ilmanen1995

open Function Set

namespace MaterialCenteredBankFamily

variable {M : Type*} [TopologicalSpace M] {A : Set M} {x : M} {ι J : Type}

/-- Reindex the same open bank sets on the same physical window. -/
public def reindex (B : MaterialCenteredBankFamily A x ι) (e : J ≃ ι) :
    MaterialCenteredBankFamily A x J := by
  refine ⟨⟨B.banks.window, B.banks.isOpen_window, B.banks.mem_window,
    B.banks.bank ∘ e, fun j ↦ B.banks.open_bank (e j), fun j ↦ B.banks.connected_bank (e j),
    fun _ _ h ↦ B.banks.disjoint_bank (e.injective.ne h), ?_⟩, fun j ↦ B.approaches (e j), ?_⟩
  · rw [← B.banks.union_bank]
    exact e.surjective.iUnion_comp B.banks.bank
  · intro W hW hx
    obtain ⟨V, hV, hxV, hSub, hConn⟩ := B.shrink W hW hx
    exact ⟨V, hV, hxV, hSub, fun j ↦ hConn (e j)⟩

/-- Relabeling leaves the actual open representative, hence its side germ,
unchanged. -/
@[simp] public theorem ofBank_reindex (B : MaterialCenteredBankFamily A x ι)
    (e : J ≃ ι) (j : J) : MaterialBankGerm.ofBank (B.reindex e) j =
      MaterialBankGerm.ofBank B (e j) := by
  apply Quotient.sound
  exact Filter.Eventually.of_forall (fun _ ↦ Iff.rfl)

end MaterialCenteredBankFamily

namespace MaterialCutOpen

variable {M : Type*} [TopologicalSpace M] {A : Set M} {x : M} {J : Type}

/-- Once the lifted physical fiber is enumerated bijectively, its labels
can index any true centered family at that point without changing a shore. -/
public theorem exists_centeredBankFamily_of_boundaryFiberEquiv (hx : x ∈ frontier A)
    {ι : Type} (B : MaterialCenteredBankFamily A x ι)
    (e : J ≃ {y : ↥(boundary A) // y.val.project.val = x}) :
    ∃ B' : MaterialCenteredBankFamily A x J, ∀ j,
      (e j).val.val = ⟨⟨x, frontier_subset_closure hx⟩, MaterialBankGerm.ofBank B' j⟩ := by
  let reindex := e.trans (boundaryFiberEquivBank hx B).symm
  refine ⟨B.reindex reindex, fun j ↦ ?_⟩
  rw [MaterialCenteredBankFamily.ofBank_reindex, ← boundaryFiberEquivBank_apply hx B]
  simp [reindex]

end MaterialCutOpen

end LeanGeometry.Ilmanen1995
