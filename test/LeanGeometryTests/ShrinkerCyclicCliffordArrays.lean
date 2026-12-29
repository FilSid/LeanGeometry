module

import LeanGeometry.Analysis.CyclicCliffordArrays
import Mathlib.Util.AssertNoSorry

open LeanGeometry.CyclicClifford

example (k : ℕ) : Fintype (EvenMask k) := inferInstance

example (k : ℕ) : Fintype (OddMask k) := inferInstance

example {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (T : E →L[ℂ] F) (u : ι → E) (s : ι) :
    arrayMap T ι u s = T (u s) :=
  arrayMap_apply T ι u s

example {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (χ : ℂˣ) (U : E →L[ℂ] E) (card : ι → ℕ) (u : ι → E) (s : ι) :
    weightedAction χ U ι card u s = ((↑(χ⁻¹) : ℂ) ^ card s) • U (u s) :=
  weightedAction_apply χ U ι card u s

assert_no_sorry EvenMask
assert_no_sorry OddMask
assert_no_sorry arrayMap
assert_no_sorry arrayMap_apply
assert_no_sorry weightedAction
assert_no_sorry weightedAction_apply
