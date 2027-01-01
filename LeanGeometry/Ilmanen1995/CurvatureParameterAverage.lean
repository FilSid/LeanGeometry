module

public import LeanGeometry.Ilmanen1995.UniformCurvature
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Time averaging the parameter-dependent curvature estimate -/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Set
open scoped ENNReal

/-- Time averaging in Ilmanen's proof of Theorem 4 (p. 11), retaining the parameter of (10).
The half-open time interval permits the singular endpoint. Taking the parameter
to be one half gives finiteness before passage to real values. -/
public theorem curvature_average_of_parameter_estimate (L P : ℝ → ℝ≥0∞)
    {t r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D) (G : ℕ)
    (hSlice : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s ∈ Ico (t - r ^ 2) t,
      ENNReal.ofReal (1 - ε) * L s ≤ P s +
        ENNReal.ofReal (4 * Real.pi * (G : ℝ) + 96 * gaussianBallGrowthConstant * D / ε))
    (hMean : (∫⁻ s in Ico (t - r ^ 2) t, P s) ≤
      ENNReal.ofReal ((16 * Real.pi * Real.exp 1 + 8 * gaussianBallGrowthConstant) * D * r ^ 2)) :
    let e := (ENNReal.ofReal (r ^ 2))⁻¹ * ∫⁻ s in Ico (t - r ^ 2) t, L s
    e < ⊤ ∧ ∀ ε : ℝ, 0 < ε →
      (1 - ε) * e.toReal ≤ 4 * Real.pi * (G : ℝ) + integralCurvatureConstant * D / ε := by
  intro e
  let K := (16 * Real.pi * Real.exp 1 + 8 * gaussianBallGrowthConstant) * D
  have hg : 0 ≤ gaussianBallGrowthConstant := by unfold gaussianBallGrowthConstant; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have havg (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
      ENNReal.ofReal (1 - ε) * e ≤
        ENNReal.ofReal (4 * Real.pi * (G : ℝ) + integralCurvatureConstant * D / ε) := by
    let C := 4 * Real.pi * (G : ℝ) + 96 * gaussianBallGrowthConstant * D / ε
    have hC : 0 ≤ C := by unfold C; positivity
    have hI : ENNReal.ofReal (1 - ε) * (∫⁻ s in Ico (t - r ^ 2) t, L s) ≤
        ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (K + C) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (setLIntegral_mono' measurableSet_Ico (g := fun s ↦ P s + ENNReal.ofReal C)
        (hSlice ε hε hε₁)).trans ?_
      rw [lintegral_add_right _ measurable_const, setLIntegral_const,
        Real.volume_Ico, sub_sub_cancel]
      refine (add_le_add hMean le_rfl).trans_eq ?_
      change ENNReal.ofReal (K * r ^ 2) + _ = _
      rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_add hK hC, ← add_mul, mul_comm]
    have hKε : K ≤ K / ε :=
      (le_div_iff₀ hε).mpr (mul_le_of_le_one_right hK hε₁)
    unfold e
    rw [mul_left_comm]
    refine (mul_le_mul_right hI _).trans ?_
    rw [ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr)).ne'
      ENNReal.ofReal_ne_top]
    apply ENNReal.ofReal_le_ofReal
    refine (add_le_add_left hKε C).trans_eq ?_
    unfold K C integralCurvatureConstant
    ring
  have hC := integralCurvatureConstant_pos
  constructor
  · refine lt_top_iff_ne_top.mpr fun he ↦ ?_
    have h := havg (1 / 2) (by norm_num) (by norm_num)
    rw [he, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num : 0 < (1 : ℝ) - 1 / 2)).ne'] at h
    exact ENNReal.ofReal_lt_top.not_ge h
  intro ε hε
  by_cases hε₁ : ε ≤ 1
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (havg ε hε hε₁)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hε₁),
      ENNReal.toReal_ofReal (by positivity)] at h
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hε₁))
      ENNReal.toReal_nonneg).trans (by positivity)

end LeanGeometry.Ilmanen1995
