module

import LeanGeometry.Analysis.RadialProperMap
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

example {m n : ℕ} {F : (Fin m → ℂ) → (Fin n → ℂ)}
    (hF : Continuous F) (hzero : ∀ x, F x = F 0 → x = 0)
    (hg : ∀ r : ℝ, 1 ≤ r → ∀ x, r * ‖F x - F 0‖ ≤ ‖F (r • x) - F 0‖) :
    IsClosedMap F :=
  (isProperMap_of_radial_growth hF hzero hg).isClosedMap

-- The unit sphere is empty in the zero-dimensional case.
example {Y : Type*} [NormedAddCommGroup Y] (y : Y) :
    IsProperMap (fun _ : Fin 0 → ℂ ↦ y) := by
  exact isProperMap_of_radial_growth continuous_const
    (fun _ _ ↦ Subsingleton.elim _ _) (fun _ _ _ ↦ by simp)

assert_no_sorry isProperMap_of_radial_growth

end LeanGeometry
