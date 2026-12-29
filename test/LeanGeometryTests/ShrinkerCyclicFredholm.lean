module

import LeanGeometry.Analysis.CyclicFredholm
import Mathlib.Util.AssertNoSorry

open LeanGeometry.CyclicClifford LeanGeometry.CyclicFredholm Module

variable {W H : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace W] [CompleteSpace H]
  {p k : ℕ} {χ : ℂˣ}

example (hp : 0 < p) (hχ : χ ≠ 1)
    (T : W →L[ℂ] H) (U : W →L[ℂ] W) (V : H →L[ℂ] H)
    (hT : Function.Surjective T) (hU : U ^ p = 1) (hTU : T.comp U = V.comp T)
    (hker : finrank ℂ T.ker = 1) (hfix : ∀ x, T x = 0 → U x = x)
    (e : (EvenMask k → W) ≃L[ℂ] (OddMask k → W))
    (f : (EvenMask k → H) ≃L[ℂ] (OddMask k → H))
    (he : e.toContinuousLinearMap.comp (weightedAction χ U (EvenMask k) (fun i ↦ i.val.card)) =
      (weightedAction χ U (OddMask k) (fun i ↦ i.val.card)).comp e.toContinuousLinearMap)
    (hf : f.toContinuousLinearMap.comp (weightedAction χ V (EvenMask k) (fun i ↦ i.val.card)) =
      (weightedAction χ V (OddMask k) (fun i ↦ i.val.card)).comp f.toContinuousLinearMap)
    (hK : IsCompactOperator ((arrayMap T (OddMask k)).comp e.toContinuousLinearMap -
      f.toContinuousLinearMap.comp (arrayMap T (EvenMask k)))) : False :=
  false_of_array_equivs hp hχ T U V hT hU hTU hker hfix e f he hf hK

assert_no_sorry LeanGeometry.CyclicFredholm.false_of_array_equivs
