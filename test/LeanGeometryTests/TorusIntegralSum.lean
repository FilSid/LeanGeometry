module

import LeanGeometry.Analysis.TorusIntegralSum
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open Metric Set

variable {H : Type*} [Fintype H] {n : ℕ}
    (c : Fin n → ℂ) (R : Fin n → ℝ) (hR : ∀ i, 0 < R i)
    (G : H → (Fin n → ℂ) → ℂ)
    (hG : ∀ g, ContinuousOn (G g) (univ.pi fun i ↦ sphere (c i) (R i)))

include hR hG

example (F : (Fin n → ℂ) → ℂ)
    (he : ∀ w ∈ univ.pi (fun i ↦ sphere (c i) (R i)), F w = ∑ g, G g w) :
    (∯ w in T(c, R), F w) = ∑ g, (∯ w in T(c, R), G g w) :=
  torusIntegral_eq_sum_of_eqOn c R hR F G hG he

-- The extension by zero can be discontinuous at boundary points.
example :
    let K := univ.pi (fun i ↦ sphere (c i) (R i))
    (∯ w in T(c, R), K.indicator (fun z ↦ ∑ g, G g z) w) =
      ∑ g, (∯ w in T(c, R), G g w) := by
  intro K
  exact torusIntegral_eq_sum_of_eqOn c R hR _ G hG (fun _ hw ↦ indicator_of_mem hw _)

assert_no_sorry torusIntegral_eq_sum_of_eqOn

end LeanGeometry
