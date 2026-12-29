module

import LeanGeometry.KahlerRicciFlow.CalabiFactor
import Mathlib.Util.AssertNoSorry

namespace KAWA
open Matrix
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {g b : ↥(closedForms n X)} {z : Fin n → ℂ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

assert_no_sorry KAWA.calabiDissipation_eq_of_factor

example (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target) {P Q : M}
    (hP : (metricMatrix g e z)⁻¹ = P * Pᴴ) (hQ : (metricMatrix g e z)⁻¹ = Q * Qᴴ) :
    calabiDissipation b g e z P = calabiDissipation b g e z Q :=
  calabiDissipation_eq_of_factor hg e hz hP hQ

-- Transfer a dissipative bound in one frame to a gradient bound in another.
example (hb : IsKahler b) (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target)
    {P Q : M} (hP : (metricMatrix g e z)⁻¹ = P * Pᴴ) (hQ : (metricMatrix g e z)⁻¹ = Q * Qᴴ)
    {C : ℝ} (hC : calabiDissipation b g e z Q ≤ C) :
    gradientNormSq hg (calabiFunction hb hg) (e.val.symm z) ≤
      2 * calabiFunction hb hg (e.val.symm z) * C := by
  refine (gradientNormSq_calabiFunction_le hb hg e hz hP).trans ?_
  rw [calabiDissipation_eq_of_factor hg e hz hP hQ]
  exact mul_le_mul_of_nonneg_left hC (mul_nonneg zero_le_two (calabiFunction_nonneg hb hg _))

end KAWA
