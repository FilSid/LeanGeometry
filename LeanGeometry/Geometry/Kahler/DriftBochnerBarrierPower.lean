module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A smooth shifted power for the exterior drift comparison

For a drift eigenvalue above the soliton scale, the exponent in the
squared barrier is rate / a − 1. A fixed shift absorbs the constant part
of the potential drift and the positive part of the second derivative.
The smoothing changes the power only inside a fixed sublevel set.
-/

public section
namespace LeanGeometry.Kahler

open Real Filter
open scoped ContDiff Topology

private noncomputable def smoothBase (C s : ℝ) : ℝ :=
  1 + smoothTransition (s - C - 1) * (s - C - 1)

private theorem smoothBase_pos (C s : ℝ) : 0 < smoothBase C s := by
  unfold smoothBase
  by_cases h : s - C - 1 ≤ 0
  · rw [smoothTransition.zero_of_nonpos h, zero_mul, add_zero]
    exact one_pos
  exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (smoothTransition.nonneg _) (le_of_not_ge h))

private theorem smoothBase_le {C s : ℝ} (hC : 0 ≤ C) (hs : 1 ≤ s) :
    smoothBase C s ≤ s := by
  unfold smoothBase
  by_cases h : s - C - 1 ≤ 0
  · rw [smoothTransition.zero_of_nonpos h, zero_mul, add_zero]
    exact hs
  have ht := mul_le_mul_of_nonneg_right (smoothTransition.le_one (s - C - 1)) (le_of_not_ge h)
  linarith only [ht, hC]

private theorem smoothBase_eq {C s : ℝ} (hs : C + 2 < s) : smoothBase C s = s - C := by
  unfold smoothBase
  rw [smoothTransition.one_of_one_le (by linarith), one_mul]
  ring

private theorem deriv_power {C s : ℝ} (hs : C + 2 < s) (q : ℝ) :
    deriv (fun t ↦ smoothBase C t ^ q) s = q * (s - C) ^ (q - 1) := by
  have he : (fun t ↦ smoothBase C t ^ q) =ᶠ[𝓝 s] fun t ↦ (t - C) ^ q := by
    filter_upwards [lt_mem_nhds hs] with t ht
    rw [smoothBase_eq ht]
  rw [he.deriv_eq, (((hasDerivAt_id' s).sub_const C).rpow_const
    (p := q) (Or.inl (by dsimp; linarith))).deriv, one_mul]

private theorem deriv_deriv_power {C s : ℝ} (hs : C + 2 < s) (q : ℝ) :
    deriv (deriv (fun t ↦ smoothBase C t ^ q)) s =
      q * ((q - 1) * (s - C) ^ (q - 1 - 1)) := by
  have he : deriv (fun t ↦ smoothBase C t ^ q) =ᶠ[𝓝 s] fun t ↦ q * (t - C) ^ (q - 1) := by
    filter_upwards [lt_mem_nhds hs] with t ht
    exact deriv_power ht q
  rw [he.deriv_eq, ((((hasDerivAt_id' s).sub_const C).rpow_const
    (p := q - 1) (Or.inl (by dsimp; linarith))).const_mul q).deriv, one_mul]

private theorem shifted_power_estimate {a q κ C s v : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hC : κ + 4 * a * max (q - 1) 0 < 2 * a * C)
    (hs : 2 * C < s) (ht : 0 < s - C) (hv : 0 ≤ v) (hb : v ≤ 2 * a * s) :
    q * (s - C) ^ (q - 1) * (κ - 2 * a * s) +
      q * ((q - 1) * (s - C) ^ (q - 1 - 1)) * v < -2 * a * q * (s - C) ^ q := by
  let M := max (q - 1) 0
  let t := s - C
  have hv' : (q - 1) * v ≤ M * (4 * a * t) := by
    apply mul_le_mul (le_max_left _ _) _ hv (le_max_right _ _)
    exact hb.trans (by
      have hd : s ≤ 2 * t := by unfold t; linarith
      linarith only [mul_le_mul_of_nonneg_left hd ha.le])
  have hd : t * (κ - 2 * a * s) + (q - 1) * v < -2 * a * t ^ 2 := by
    have hc := mul_lt_mul_of_pos_left hC ht
    unfold t M at *
    linarith only [hv', hc]
  have h₁ : t ^ (q - 1) = t ^ (q - 1 - 1) * t := by
    rw [rpow_sub_one ht.ne' (q - 1), div_mul_cancel₀ _ ht.ne']
  have h₂ : t ^ q = t ^ (q - 1) * t := by
    rw [rpow_sub_one ht.ne' q, div_mul_cancel₀ _ ht.ne']
  rw [h₂, h₁]
  linarith only [mul_lt_mul_of_pos_left hd (mul_pos hq (rpow_pos_of_pos ht (q - 1 - 1)))]

/-- A globally smooth positive scalar barrier with sharp growth and a strict
exterior differential inequality, uniform over admissible gradient energies. -/
theorem exists_smooth_power_barrier {a rate : ℝ} (ha : 0 < a) (hrate : a < rate) (κ : ℝ) :
    ∃ (g : ℝ → ℝ) (R : ℝ), ContDiff ℝ ∞ g ∧ (∀ t, 0 < g t) ∧
      (∀ t, 1 ≤ t → g t ^ 2 ≤ t ^ (rate / a - 1)) ∧
      ∀ t v, R < t → 0 ≤ v → v ≤ 2 * a * t →
        deriv g t * (κ - 2 * a * t) + deriv (deriv g) t * v < (a - rate) * g t := by
  let q := (rate / a - 1) / 2
  have hq : 0 < q := half_pos (sub_pos.mpr ((one_lt_div ha).mpr hrate))
  let D := (κ + 4 * a * max (q - 1) 0) / (2 * a)
  let C := max 2 (D + 1)
  have hC : 2 ≤ C := le_max_left _ _
  have hD : D < C := lt_of_lt_of_le (lt_add_one D) (le_max_right _ _)
  have hc := (div_lt_iff₀ (show 0 < 2 * a by positivity)).mp hD
  rw [mul_comm C] at hc
  have hB : ContDiff ℝ ∞ (smoothBase C) := by
    have h : ContDiff ℝ ∞ (fun t : ℝ ↦ t - C - 1) :=
      (contDiff_id.sub contDiff_const).sub contDiff_const
    have hS : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff (n := ⊤)
    exact contDiff_const.add ((hS.comp h).mul h)
  refine ⟨fun t ↦ smoothBase C t ^ q, 2 * C,
    hB.rpow_const_of_ne (fun t ↦ (smoothBase_pos C t).ne'),
    fun t ↦ rpow_pos_of_pos (smoothBase_pos C t) q, ?_, ?_⟩
  · intro t ht
    rw [← rpow_mul_natCast (smoothBase_pos C t).le,
      show q * (↑(2 : ℕ) : ℝ) = rate / a - 1 by unfold q; push_cast; ring]
    exact rpow_le_rpow (smoothBase_pos C t).le (smoothBase_le (by linarith) ht)
      (sub_nonneg.mpr ((one_lt_div ha).mpr hrate).le)
  intro t v ht hv hb
  have ht' : C + 2 < t := by linarith
  have he : a - rate = -2 * a * q := by
    unfold q
    linarith only [div_mul_cancel₀ rate ha.ne']
  dsimp only
  rw [deriv_power ht', deriv_deriv_power ht', smoothBase_eq ht', he]
  exact shifted_power_estimate ha hq hc ht (by linarith) hv hb

end LeanGeometry.Kahler
