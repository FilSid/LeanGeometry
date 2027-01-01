module

import LeanGeometry.Analysis.IntegralPreimageCover
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Util.AssertNoSorry

open LeanGeometry MeasureTheory Set TopologicalSpace

variable {m : ℕ} {Q : Type*} [TopologicalSpace Q]
local notation "E" => (Fin (m + 1) → ℂ)

example {B : Set Q} [SecondCountableTopology B] {U V : Set E} {p q : E → Q} {f g : E → ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hp : ContinuousOn p U) (hq : ContinuousOn q V)
    (hf : Integrable f) (hg : Integrable g)
    (h : ∀ b ∈ B, ∃ W : Set Q, IsOpen W ∧ b ∈ W ∧ W ⊆ B ∧
      ∀ O : Set Q, IsOpen O →
        (∫ x in U ∩ p ⁻¹' (W \ O), f x) = ∫ y in V ∩ q ⁻¹' (W \ O), g y) :
    (∫ x in U ∩ p ⁻¹' B, f x) = ∫ y in V ∩ q ⁻¹' B, g y :=
  setIntegral_inter_preimage_eq_of_locally IsLindelof.of_coe hU hV hp hq hf hg h

assert_no_sorry LeanGeometry.setIntegral_inter_preimage_eq_of_locally
