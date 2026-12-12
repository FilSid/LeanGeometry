module

import LeanGeometry.Ilmanen1995.MaterialBankGerms

/-! Pointwise equality of membership propositions was the v4.35 Mathlib
definition of eventual equality of sets. The v4.36 relation is equivalent. -/

open LeanGeometry.Ilmanen1995

example {M : Type*} [TopologicalSpace M] {A : Set M} {x : M}
    (s t : MaterialBankGermRepresentative A x) :
    (materialBankGermSetoid A x).r s t ↔
      Filter.EventuallyEq (nhds x) (fun y ↦ y ∈ s.val) (fun y ↦ y ∈ t.val) := by
  change Filter.EventuallyEqSet (nhds x) s.val t.val ↔ _
  exact ⟨fun h ↦ h.mono fun _ hst ↦ propext hst,
    fun h ↦ h.mono fun _ hst ↦ iff_of_eq hst⟩

open Set

-- The generated unfolding equation remains usable even if it is now generated
-- on demand instead of appearing in an unrelated consumer's export table.
example (U : Set ℂ) (edges : List (ℂ × ℂ)) :
    planarCrosscutDomain U edges =
      match edges with
      | [] => U
      | e :: rest => planarCrosscutDomain (U \ segment ℝ e.1 e.2) rest :=
  planarCrosscutDomain.eq_def U edges
