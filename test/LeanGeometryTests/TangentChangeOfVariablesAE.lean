module

import LeanGeometry.Bridges.Kahler.TangentChangeOfVariablesAE
import LeanGeometry.Geometry.Complex.ReflectionPower
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler

open MeasureTheory Set

variable {m : ℕ}
local notation "V" => (Fin m → ℂ)

assert_no_sorry integrableOn_and_setIntegral_eq_of_ae_image

example {H : Type*} [Group H] {ρ : ContRepresentation ℂ H V}
    {D : Submodule ℂ V} (B : ReflectionCoordinates ρ D) {S N : Set V} {g : V → ℂ}
    (hs : MeasurableSet S) (hi : InjOn B.normalPower S) (hn : volume N = 0)
    (hf : IntegrableOn (fun p ↦ |(fderiv ℝ B.normalPower p).det| • g (B.normalPower p)) S) :
    IntegrableOn g (B.normalPower '' S ∪ N) ∧
      (∫ y in B.normalPower '' S ∪ N, g y) =
        ∫ p in S, |(fderiv ℝ B.normalPower p).det| • g (B.normalPower p) := by
  refine integrableOn_and_setIntegral_eq_of_ae_image (A' := fderiv ℝ B.normalPower)
    hs (fun p _ ↦ ?_) hi ?_ (fun _ _ ↦ rfl) hf
  · exact ((B.contDiff_normalPower.differentiable (by simp) p).restrictScalars ℝ).hasFDerivAt
  · have hn' : ∀ᵐ p, p ∉ N := ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hn)
    filter_upwards [hn'] with p hp
    simp [hp]

end LeanGeometry.Kahler
