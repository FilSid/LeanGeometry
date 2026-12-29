module

import LeanGeometry.KahlerRicciFlow.CalabiKato
import Mathlib.Util.AssertNoSorry

namespace KAWA
open Matrix Complex
open scoped Manifold ContDiff ComplexOrder MatrixOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {g b : ↥(closedForms n X)} {z : Fin n → ℂ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

assert_no_sorry KAWA.calabiDirectionSq
assert_no_sorry KAWA.calabiDirectionSq_nonneg
assert_no_sorry KAWA.sq_deriv_calabiEnergy_le
assert_no_sorry KAWA.calabiDissipation
assert_no_sorry KAWA.calabiDissipation_nonneg
assert_no_sorry KAWA.gradientNormSq_calabiFunction_le

noncomputable example (e : Chart n X) (v : V) : ℝ := calabiDirectionSq b g e z v
example (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target) (v : V) :
    0 ≤ calabiDirectionSq b g e z v := calabiDirectionSq_nonneg hg e hz v

example (hb : IsKahler b) (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target) (v : V) :
    (fderiv ℝ (calabiEnergy b g e) z v)^2 ≤
      4 * calabiEnergy b g e z * calabiDirectionSq b g e z v :=
  sq_deriv_calabiEnergy_le hb hg e hz v

noncomputable example (e : Chart n X) (P : M) : ℝ := calabiDissipation b g e z P
example (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target) (P : M) :
    0 ≤ calabiDissipation b g e z P := calabiDissipation_nonneg hg e hz P

example (hb : IsKahler b) (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target)
    {P : M} (hP : (metricMatrix g e z)⁻¹ = P * Pᴴ) :
    gradientNormSq hg (calabiFunction hb hg) (e.val.symm z) ≤
      2 * calabiFunction hb hg (e.val.symm z) * calabiDissipation b g e z P :=
  gradientNormSq_calabiFunction_le hb hg e hz hP


-- Obtain the factor instead of assuming a factorization as input.
example (hb : IsKahler b) (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target) :
    ∃ P : M, (metricMatrix g e z)⁻¹ = P * Pᴴ ∧
      gradientNormSq hg (calabiFunction hb hg) (e.val.symm z) ≤
        2 * (1 + calabiFunction hb hg (e.val.symm z)) * calabiDissipation b g e z P := by
  obtain ⟨P,_,hP⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.mp
    (metricMatrix_posDef hg e hz).inv.isStrictlyPositive
  refine ⟨P,hP,(gradientNormSq_calabiFunction_le hb hg e hz (P := P) hP).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) zero_le_two) (calabiDissipation_nonneg hg e hz P)

end KAWA
