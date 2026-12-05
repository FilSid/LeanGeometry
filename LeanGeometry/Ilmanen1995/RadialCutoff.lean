module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The radial cutoff in the local Gauss–Bonnet estimate

The annular part of the quadratic cutoff has derivative square proportional to
the cutoff itself. Young's inequality absorbs the curvature term and leaves
two error terms. The last lemma controls when the sum of those terms can be
bounded by the single printed term in (10).
-/

public section

namespace LeanGeometry.Ilmanen1995

/-- On the annulus the quadratic radial profile has derivative square equal to
the profile times `4 / (R - 1) ^ 2`. -/
theorem radial_cutoff_deriv_sq (R s : ℝ) :
    (deriv (fun u : ℝ ↦ ((R - u) / (R - 1)) ^ 2) s) ^ 2 =
      4 / (R - 1) ^ 2 * ((R - s) / (R - 1)) ^ 2 := by
  have hsub : HasDerivAt (fun u : ℝ ↦ R - u) (-1) s := HasDerivAt.const_sub R (hasDerivAt_id s)
  have hdiv : HasDerivAt (fun u : ℝ ↦ (R - u) / (R - 1)) (-1 / (R - 1)) s :=
    hsub.div_const (R - 1)
  change (deriv ((fun u : ℝ ↦ (R - u) / (R - 1)) ^ 2) s) ^ 2 = _
  rw [(HasDerivAt.pow hdiv 2).deriv]
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

/-- The pointwise Young bound used to absorb the curvature factor in (14). -/
theorem cutoff_curvature_young {weight : ℝ} (hweight : 0 < weight) (gradient curvature : ℝ) :
    4 * gradient * curvature ≤ weight * curvature ^ 2 + 4 * gradient ^ 2 / weight := by
  apply le_of_mul_le_mul_right ?_ hweight
  rw [add_mul, div_mul_cancel₀ _ hweight.ne']
  nlinarith only [sq_nonneg (weight * curvature - 2 * gradient)]

/-- The sum of the two cutoff costs in the proof of (10) is bounded by the
printed single term if `ε ≤ R / (R - 1)`. In particular, `ε ≤ 1` suffices. -/
theorem cutoff_remainder_le {R D ε : ℝ} (hR : 1 < R) (hD : 0 ≤ D) (hε : 0 < ε)
    (hεR : ε ≤ R / (R - 1)) :
    8 * Real.pi * D * R / (R - 1) + 16 * Real.pi * D * R ^ 2 / (ε * (R - 1) ^ 2) ≤
      24 * Real.pi * D * R ^ 2 / (ε * (R - 1) ^ 2) := by
  have hgap : 0 < R - 1 := sub_pos.mpr hR
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hscale : ε * (R - 1) ≤ R := (le_div_iff₀ hgap).mp hεR
  have hcoeff : 0 ≤ 8 * Real.pi * D * R := by positivity
  have hradial : 8 * Real.pi * D * R / (R - 1) ≤
      8 * Real.pi * D * R ^ 2 / (ε * (R - 1) ^ 2) := by
    apply (div_le_div_iff₀ hgap (mul_pos hε (pow_pos hgap _))).mpr
    calc
      _ = (8 * Real.pi * D * R * (ε * (R - 1))) * (R - 1) := by ring
      _ ≤ (8 * Real.pi * D * R * R) * (R - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hcoeff) hgap.le
      _ = _ := by ring
  calc
    _ ≤ 8 * Real.pi * D * R ^ 2 / (ε * (R - 1) ^ 2) +
        16 * Real.pi * D * R ^ 2 / (ε * (R - 1) ^ 2) := add_le_add hradial le_rfl
    _ = _ := by ring

end LeanGeometry.Ilmanen1995
