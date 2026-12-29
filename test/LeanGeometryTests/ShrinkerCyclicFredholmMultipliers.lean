module

import LeanGeometry.Analysis.CyclicFredholmMultipliers
import Mathlib.Util.AssertNoSorry

open LeanGeometry.CyclicFredholm Module

variable {W H : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace W] [CompleteSpace H]
  {p k : ℕ} {χ : ℂˣ}

example (hp : 0 < p) (hχ : χ ≠ 1)
    (T : W →L[ℂ] H) (U : W →L[ℂ] W) (V : H →L[ℂ] H)
    (hT : Function.Surjective T) (hU : U ^ p = 1) (hTU : T.comp U = V.comp T)
    (hker : finrank ℂ T.ker = 1) (hfix : ∀ x, T x = 0 → U x = x)
    (A B : Fin k → W →L[ℂ] W) (A' B' : Fin k → H →L[ℂ] H)
    (hAA : ∀ i j, Commute (A i) (A j)) (hBB : ∀ i j, Commute (B i) (B j))
    (hAB : ∀ i j, Commute (A i) (B j)) (hsum : ∑ i, (A i).comp (B i) = 1)
    (hAA' : ∀ i j, Commute (A' i) (A' j)) (hBB' : ∀ i j, Commute (B' i) (B' j))
    (hAB' : ∀ i j, Commute (A' i) (B' j)) (hsum' : ∑ i, (A' i).comp (B' i) = 1)
    (hA : ∀ i, U.comp (A i) = (χ : ℂ) • (A i).comp U)
    (hB : ∀ i, U.comp (B i) = (↑(χ⁻¹) : ℂ) • (B i).comp U)
    (hA' : ∀ i, V.comp (A' i) = (χ : ℂ) • (A' i).comp V)
    (hB' : ∀ i, V.comp (B' i) = (↑(χ⁻¹) : ℂ) • (B' i).comp V)
    (hKA : ∀ i, IsCompactOperator (T.comp (A i) - (A' i).comp T))
    (hKB : ∀ i, IsCompactOperator (T.comp (B i) - (B' i).comp T)) : False :=
  false_of_cyclic_multipliers hp hχ T U V hT hU hTU hker hfix A B A' B'
    hAA hBB hAB hsum hAA' hBB' hAB' hsum' hA hB hA' hB' hKA hKB

assert_no_sorry LeanGeometry.CyclicFredholm.false_of_cyclic_multipliers
