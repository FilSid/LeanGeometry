module

import LeanGeometry.Analysis.IntegralPieces
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open MeasureTheory Set Function

-- A countable decomposition in tangent coordinates on a complex hyperplane.
example {m : ℕ} {T : ℕ → Set (Fin m → ℂ)} {f : (Fin m → ℂ) → ℂ}
    (g : ℕ → (Fin m → ℂ) → ℂ) (hm : ∀ i, MeasurableSet (T i))
    (hd : Pairwise (Disjoint on T)) (hf : Integrable f) (he : ∀ i, EqOn (g i) f (T i)) :
    (∀ i, IntegrableOn (g i) (T i) volume) ∧
    Summable (fun i ↦ ‖∫ p in T i, g i p‖) ∧
    HasSum (fun i ↦ ∫ p in T i, g i p) (∫ p in ⋃ i, T i, f p) :=
  hasSum_setIntegral_of_eqOn g hm hd hf he

assert_no_sorry LeanGeometry.hasSum_setIntegral_of_eqOn

end LeanGeometry
