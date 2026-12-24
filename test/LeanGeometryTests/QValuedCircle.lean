module

import LeanGeometry.GMT.QValued.DLSCircleIrreducible
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedCircle
open LeanGeometry.QValued MeasureTheory Set
open scoped ENNReal
variable {n Q : ℕ} {p : ℝ≥0∞} {f : ℝ → Sym (EuclideanSpace ℝ (Fin n)) Q}
example (hQ : 0 < Q) (hf : IsCircleSobolev p f) :
    (∃ l : List (CirclePiece (EuclideanSpace ℝ (Fin n))), l ≠ [] ∧
      (∀ g ∈ l, IsCircleIrreducible p g.2) ∧
      (l.map Sigma.fst).sum = Q ∧ ∀ x ∈ Icc 0 (2 * Real.pi),
        (l.map fun g => (g.2 x).val).sum = (f x).val) ∧
    (IsCircleIrreducible p f ↔ (∀ t ∈ Icc 0 (2 * Real.pi), dlsSupportCard (f t) = Q) ∧
      ∃ h, IsCircleCover p f h) ∧
    (IsCircleIrreducible p f → Nat.card {h : ℝ → EuclideanSpace ℝ (Fin n) // IsCircleCover p f h} = Q) :=
  dls_proposition_1_5 hQ hf

example (h : IsCircleIrreducible p f) :
    ∃ H : ℝ → EuclideanSpace ℝ (Fin n), H (2 * Real.pi) = H 0 ∧
    AbsolutelyContinuousOnInterval H 0 (2 * Real.pi) ∧
    MemLp (deriv H) p (volume.restrict (Icc 0 (2 * Real.pi))) ∧
    ∀ x ∈ Icc 0 (2 * Real.pi),
      (List.ofFn (fun i : Fin Q => H ((x + 2 * Real.pi * i.val) / Q)) :
        Multiset (EuclideanSpace ℝ (Fin n))) = (f x).val := by
  obtain ⟨H,_,he,_,ha,_,hd,hv⟩ := ((dls_proposition_1_5 h.1 h.2.1).2.1.mp h).2
  exact ⟨H,he,ha,hd,hv⟩

assert_no_sorry LeanGeometry.QValued.dlsRootAngle
assert_no_sorry LeanGeometry.QValued.dlsRootAngle_strictMono
assert_no_sorry LeanGeometry.QValued.dlsRootAngle_mem
assert_no_sorry LeanGeometry.QValued.exists_dlsRootAngle
assert_no_sorry LeanGeometry.QValued.IsCyclicSelection.descend
assert_no_sorry LeanGeometry.QValued.isCyclicSelection_root
assert_no_sorry LeanGeometry.QValued.dls_glue_sectors
assert_no_sorry LeanGeometry.QValued.IsCircleReducible
assert_no_sorry LeanGeometry.QValued.IsCircleIrreducible
assert_no_sorry LeanGeometry.QValued.CirclePiece
assert_no_sorry LeanGeometry.QValued.dls_circle_decomposition
assert_no_sorry LeanGeometry.QValued.IsCircleIrreducible.isCycleOn
assert_no_sorry LeanGeometry.QValued.IsCircleIrreducible.injective
assert_no_sorry LeanGeometry.QValued.IsCircleIrreducible.nodup
assert_no_sorry LeanGeometry.QValued.IsCircleCover
assert_no_sorry LeanGeometry.QValued.IsCircleCover.sheet_continuous
assert_no_sorry LeanGeometry.QValued.IsCircleCover.initial_mem
assert_no_sorry LeanGeometry.QValued.IsCircleIrreducible.cover_start
assert_no_sorry LeanGeometry.QValued.IsCircleCover.eq_of_initial_eq
assert_no_sorry LeanGeometry.QValued.dls_circle_irreducible_iff
assert_no_sorry LeanGeometry.QValued.IsCircleIrreducible.card_cover
assert_no_sorry LeanGeometry.QValued.dls_proposition_1_5
assert_no_sorry LeanGeometry.QValued.IsCyclicSelection
assert_no_sorry LeanGeometry.QValued.dls_circle_continuation
assert_no_sorry LeanGeometry.QValued.IsCircleIrreducible.cyclic
assert_no_sorry LeanGeometry.QValued.dls_irreducible_of_cyclic
assert_no_sorry LeanGeometry.QValued.IsCircleSelection.parametrization
assert_no_sorry LeanGeometry.QValued.IsCircleSobolev
assert_no_sorry LeanGeometry.QValued.IsCircleSelection
assert_no_sorry LeanGeometry.QValued.IsCircleSobolev.selection
assert_no_sorry LeanGeometry.QValued.IsCircleSelection.continuousOn
assert_no_sorry LeanGeometry.QValued.IsCircleSelection.sobolev

end LeanGeometryTests.QValuedCircle
