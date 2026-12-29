module

import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Util.AssertNoSorry
import LeanGeometry.Analysis.DiracSmoothingDual

/-! # Tests of the transpose identity and the two uniform error estimates -/

open DiracSmoothing MeasureTheory
open scoped ContDiff

variable {I J D : Type*} [Fintype I] [Fintype J] [Fintype D]

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [FiniteDimensional ℝ E] {K U L : Set E}

example
    (hL : IsCompact L) (hU : IsOpen U) (hLU : L ⊆ U)
    (e : D → E) {A : I → J → D → E → ℂ} {B : I → J → E → ℂ}
    (hA : ∀ i j d, ContDiffOn ℝ 1 (A i j d) U) (hB : ∀ i j, ContinuousOn (B i j) U)
    {w : I → E → ℂ} {v : J → E → ℂ} (hw : ∀ i, ContDiff ℝ 1 (w i))
    (hwL : ∀ i, tsupport (w i) ⊆ L) (hv : ∀ j, ContDiffOn ℝ 1 (v j) U) :
    ∫ x, ∑ i, w i x * firstOrder e A B v i x ∂μ =
      ∫ x, ∑ j, firstOrderTranspose e A B w j x * v j x ∂μ :=
  integral_firstOrder_eq_integral_firstOrderTranspose hL hU hLU e hA hB hw hwL hv

example
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (e : D → E) {A : I → J → D → E → ℂ} {B : I → J → E → ℂ}
    (hA : ∀ i j d, ContDiffOn ℝ 1 (A i j d) U) (hB : ∀ i j, ContinuousOn (B i j) U)
    {u : I → E → ℂ} {g : J → E → ℂ} (hu : ∀ i, MemLp (u i) 2 μ)
    (hg : ∀ j, MemLp (g j) 2 μ) (huK : ∀ i, Function.support (u i) ⊆ K)
    (hgK : ∀ j, Function.support (g j) ⊆ K)
    (hw : ∀ j (φ : E → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ y, φ y * g j y ∂μ = ∑ i, ∫ y, u i y *
        ((∑ d, A i j d y * fderiv ℝ φ y (e d)) + B i j y * φ y) ∂μ) :
    ∃ L : Set E, IsCompact L ∧ K ⊆ L ∧ L ⊆ U ∧
      ∀ ε : ℝ, 0 < ε → ∃ w : I → E → ℂ,
        (∀ i, ContDiff ℝ ∞ (w i) ∧ HasCompactSupport (w i) ∧ tsupport (w i) ⊆ L) ∧
        (∀ T : I → E → ℂ, (∀ i, MemLp (T i) 2 (μ.restrict L)) →
          ‖(∫ x, ∑ i, u i x * T i x ∂μ) - (∫ x, ∑ i, w i x * T i x ∂μ)‖ ≤
            ε * ∑ i, (eLpNorm (T i) 2 (μ.restrict L)).toReal) ∧
        ∀ v : J → E → ℂ, (∀ j, ContDiffOn ℝ 1 (v j) U) →
          ‖(∫ x, ∑ i, u i x * firstOrder e A B v i x ∂μ) -
            (∫ x, ∑ i, w i x * firstOrder e A B v i x ∂μ)‖ ≤
            ε * ∑ j, (eLpNorm (v j) 2 (μ.restrict L)).toReal :=
  exists_smooth_dual_approximation hK hU hKU e hA hB hu hg huK hgK hw

end

section

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)

example {K U : Set V}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (e : D → V) {A : I → J → D → V → ℂ} {B : I → J → V → ℂ}
    (hA : ∀ i j d, ContDiffOn ℝ ∞ (A i j d) U) (hB : ∀ i j, ContDiffOn ℝ ∞ (B i j) U)
    {u : I → V → ℂ} {g : J → V → ℂ} (hu : ∀ i, MemLp (u i) 2 volume)
    (hg : ∀ j, MemLp (g j) 2 volume) (huK : ∀ i, Function.support (u i) ⊆ K)
    (hgK : ∀ j, Function.support (g j) ⊆ K)
    (hw : ∀ j (φ : V → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ y, φ y * g j y = ∑ i, ∫ y, u i y *
        ((∑ d, A i j d y * fderiv ℝ φ y (e d)) + B i j y * φ y)) :
    ∃ L : Set V, IsCompact L ∧ K ⊆ L ∧ L ⊆ U ∧
      ∀ ε : ℝ, 0 < ε → ∃ w : I → V → ℂ,
        (∀ i, ContDiff ℝ ∞ (w i) ∧ HasCompactSupport (w i) ∧ tsupport (w i) ⊆ L) ∧
        (∀ T : I → V → ℂ, (∀ i, MemLp (T i) 2 (volume.restrict L)) →
          ‖(∫ x, ∑ i, u i x * T i x) - (∫ x, ∑ i, w i x * T i x)‖ ≤
            ε * ∑ i, (eLpNorm (T i) 2 (volume.restrict L)).toReal) ∧
        ∀ v : J → V → ℂ, (∀ j, ContDiffOn ℝ 1 (v j) U) →
          ‖(∫ x, ∑ i, u i x * ∑ j, ((∑ d, A i j d x * fderiv ℝ (v j) x (e d)) +
            B i j x * v j x)) -
            (∫ x, ∑ i, w i x * ∑ j, ((∑ d, A i j d x * fderiv ℝ (v j) x (e d)) +
              B i j x * v j x))‖ ≤
            ε * ∑ j, (eLpNorm (v j) 2 (volume.restrict L)).toReal :=
  exists_smooth_dual_approximation hK hU hKU e
    (fun i j d ↦ (hA i j d).of_le (by simp)) (fun i j ↦ (hB i j).continuousOn)
    hu hg huK hgK hw

end

assert_no_sorry DiracSmoothing.integral_firstOrder_eq_integral_firstOrderTranspose
assert_no_sorry DiracSmoothing.exists_smooth_dual_approximation
