module

import LeanGeometry.Analysis.CyclicClifford
import Mathlib.Util.AssertNoSorry

open LeanGeometry.CyclicClifford
open scoped BigOperators

section

variable {k : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  (A B : Fin k → E →L[ℂ] E) (A' B' : Fin k → F →L[ℂ] F)
  (hAA : ∀ i j, Commute (A i) (A j)) (hBB : ∀ i j, Commute (B i) (B j))
  (hAB : ∀ i j, Commute (A i) (B j)) (hsum : ∑ i, (A i).comp (B i) = 1)
  (hAA' : ∀ i j, Commute (A' i) (A' j)) (hBB' : ∀ i j, Commute (B' i) (B' j))
  (hAB' : ∀ i j, Commute (A' i) (B' j)) (hsum' : ∑ i, (A' i).comp (B' i) = 1)

example : (EvenMask k → E) ≃L[ℂ] (OddMask k → E) :=
  cliffordEquiv A B hAA hBB hAB hsum

example (χ : ℂˣ) (U : E →L[ℂ] E)
    (hA : ∀ i, U.comp (A i) = (χ : ℂ) • (A i).comp U)
    (hB : ∀ i, U.comp (B i) = (↑(χ⁻¹) : ℂ) • (B i).comp U) :
    (cliffordEquiv A B hAA hBB hAB hsum).toContinuousLinearMap.comp
        (weightedAction χ U (EvenMask k) (fun s ↦ s.val.card)) =
      (weightedAction χ U (OddMask k) (fun s ↦ s.val.card)).comp
        (cliffordEquiv A B hAA hBB hAB hsum).toContinuousLinearMap :=
  cliffordEquiv_intertwines_weightedAction A B hAA hBB hAB hsum χ U hA hB

example (T : E →L[ℂ] F)
    (hA : ∀ i, IsCompactOperator (T.comp (A i) - (A' i).comp T))
    (hB : ∀ i, IsCompactOperator (T.comp (B i) - (B' i).comp T)) :
    IsCompactOperator ((arrayMap T (OddMask k)).comp
        (cliffordEquiv A B hAA hBB hAB hsum).toContinuousLinearMap -
      (cliffordEquiv A' B' hAA' hBB' hAB' hsum').toContinuousLinearMap.comp
        (arrayMap T (EvenMask k))) :=
  isCompactOperator_cliffordEquiv_commutator T A B A' B'
    hAA hBB hAB hsum hAA' hBB' hAB' hsum' hA hB

end

assert_no_sorry cliffordEquiv
assert_no_sorry cliffordEquiv_intertwines_weightedAction
assert_no_sorry isCompactOperator_cliffordEquiv_commutator
