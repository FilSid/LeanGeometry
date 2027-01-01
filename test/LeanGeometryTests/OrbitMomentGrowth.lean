module

import LeanGeometry.Geometry.Complex.OrbitMomentGrowth
import Mathlib.Data.Fintype.Sum
import Mathlib.RepresentationTheory.Continuous.Basic
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

example {H : Type*} [Group H] [Fintype H] [DecidableEq H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ)) :
    let F := fun (x : Fin n → ℂ) (a : H ⊕ H → Option (Fin n)) ↦
      ∑ g : H, ∏ i, (a i).elim 1 (ρ g x)
    ∀ r : ℝ, 1 ≤ r → ∀ x, r * ‖F x - F 0‖ ≤ ‖F (r • x) - F 0‖ :=
  mul_norm_sub_le_norm_sub_orbitMoments (H ⊕ H) ρ

assert_no_sorry mul_norm_sub_le_norm_sub_orbitMoments

end LeanGeometry
