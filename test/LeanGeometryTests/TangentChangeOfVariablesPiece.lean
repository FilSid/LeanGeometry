module

import LeanGeometry.Bridges.Kahler.TangentChangeOfVariablesPiece
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler

open MeasureTheory Set

variable {m : ℕ}
local notation "V" => (Fin m → ℂ)

assert_no_sorry integrableOn_and_setIntegral_eq_of_subset_ae_image

example {A : V → V} {A' : V → V →L[ℝ] V} {S N : Set V} {f g : V → ℂ}
    (hs : MeasurableSet S) (ha : ∀ p ∈ S, HasFDerivAt A (A' p) p)
    (hi : InjOn A S) (he : ∀ p ∈ S, f p = |(A' p).det| • g (A p))
    (hf : IntegrableOn f S) (hn : MeasurableSet N) (hz : volume N = 0) :
    MeasurableSet (S ∩ A ⁻¹' N) ∧ (∫ p in S ∩ A ⁻¹' N, f p) = 0 := by
  have hw : A '' S =ᵐ[volume] A '' S ∪ N := by
    have h : ∀ᵐ p, p ∉ N := ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hz)
    filter_upwards [h] with p hp
    simp [hp]
  obtain ⟨hm, _, h⟩ := integrableOn_and_setIntegral_eq_of_subset_ae_image
    hs ha hi hw he hf hn subset_union_right
  exact ⟨hm, h.symm.trans (setIntegral_measure_zero _ hz)⟩

end LeanGeometry.Kahler
