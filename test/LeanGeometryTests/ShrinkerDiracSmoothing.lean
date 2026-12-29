module

import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Util.AssertNoSorry
import LeanGeometry.Analysis.DiracSmoothing

/-! # Local graph approximation, including the complex chart used by the Dirac operator -/

open DiracSmoothing MeasureTheory Filter
open scoped Topology ContDiff ENNReal

variable {I J D : Type*} [Fintype I] [Fintype D]

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {K U : Set E} {p : ℝ≥0∞}

example
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (v : D → E) {A : J → I → D → E → ℂ} {B : J → I → E → ℂ}
    (hA : ∀ j i d, ContDiffOn ℝ 1 (A j i d) U) (hB : ∀ j i, ContinuousOn (B j i) U)
    {u : I → E → ℂ} {g : J → E → ℂ} (hu : ∀ i, MemLp (u i) p μ)
    (hg : ∀ j, MemLp (g j) p μ) (huK : ∀ i, Function.support (u i) ⊆ K)
    (hw : ∀ j (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ y, φ y • g j y ∂μ = ∑ i, ((∑ d,
        ∫ y, -(fderiv ℝ (fun t ↦ φ t • A j i d t) y (v d)) * u i y ∂μ) +
        ∫ y, φ y • (B j i y * u i y) ∂μ)) :
    ∃ (L : Set E) (w : ℕ → I → E → ℂ), IsCompact L ∧ L ⊆ U ∧
      (∀ n i, ContDiff ℝ ∞ (w n i) ∧ HasCompactSupport (w n i) ∧ tsupport (w n i) ⊆ L) ∧
      (∀ i, Tendsto (fun n ↦ eLpNorm (w n i - u i) p μ) atTop (𝓝 0)) ∧
      ∀ j, Tendsto (fun n ↦ eLpNorm ((fun x ↦ ∑ i, ((∑ d,
        A j i d x * fderiv ℝ (w n i) x (v d)) + B j i x * w n i x)) - g j) p μ)
          atTop (𝓝 0) :=
  exists_smooth_graph_approximation hp hp' hK hU hKU v hA hB hu hg huK hw

example
    (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (v : D → E) {A : J → I → D → E → ℂ} {B : J → I → E → ℂ}
    (hA : ∀ j i d, ContDiffOn ℝ 1 (A j i d) U) (hB : ∀ j i, ContinuousOn (B j i) U)
    {u : I → E → ℂ} {g : J → E → ℂ} (hu : ∀ i, MemLp (u i) p μ)
    (hg : ∀ j, MemLp (g j) p μ) (huK : ∀ i, Function.support (u i) ⊆ K)
    (hgK : ∀ j, Function.support (g j) ⊆ K)
    (hw : ∀ j (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ y, φ y • g j y ∂μ = ∑ i, ((∑ d,
        ∫ y, -(fderiv ℝ (fun t ↦ φ t • A j i d t) y (v d)) * u i y ∂μ) +
        ∫ y, φ y • (B j i y * u i y) ∂μ)) :
    ∃ (L : Set E) (w : ℕ → I → E → ℂ), IsCompact L ∧ L ⊆ U ∧
      (∀ n i, ContDiff ℝ ∞ (w n i) ∧ HasCompactSupport (w n i) ∧ tsupport (w n i) ⊆ L) ∧
      (∀ i, Tendsto (fun n ↦ eLpNorm (w n i - u i) p μ) atTop (𝓝 0)) ∧
      ∀ j, Tendsto (fun n ↦ eLpNorm ((fun x ↦ ∑ i, ((∑ d,
        A j i d x * fderiv ℝ (w n i) x (v d)) + B j i x * w n i x)) - g j) p μ)
          atTop (𝓝 0) :=
  exists_smooth_graph_approximation_of_local hp hp' hK hU hKU v hA hB hu hg huK hgK hw

end

section

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)

example {K U : Set V} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (v : D → V) {A : J → I → D → V → ℂ} {B : J → I → V → ℂ}
    (hA : ∀ j i d, ContDiffOn ℝ ∞ (A j i d) U) (hB : ∀ j i, ContDiffOn ℝ ∞ (B j i) U)
    {u : I → V → ℂ} {g : J → V → ℂ} (hu : ∀ i, MemLp (u i) 2 volume)
    (hg : ∀ j, MemLp (g j) 2 volume) (huK : ∀ i, Function.support (u i) ⊆ K)
    (hgK : ∀ j, Function.support (g j) ⊆ K)
    (hw : ∀ j (φ : V → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ y, φ y • g j y = ∑ i, ((∑ d,
        ∫ y, -(fderiv ℝ (fun t ↦ φ t • A j i d t) y (v d)) * u i y) +
        ∫ y, φ y • (B j i y * u i y))) :
    ∃ (L : Set V) (w : ℕ → I → V → ℂ), IsCompact L ∧ L ⊆ U ∧
      (∀ m i, ContDiff ℝ ∞ (w m i) ∧ HasCompactSupport (w m i) ∧ tsupport (w m i) ⊆ L) ∧
      (∀ i, Tendsto (fun m ↦ eLpNorm (w m i - u i) 2 volume) atTop (𝓝 0)) ∧
      ∀ j, Tendsto (fun m ↦ eLpNorm ((fun x ↦ ∑ i, ((∑ d,
        A j i d x * fderiv ℝ (w m i) x (v d)) + B j i x * w m i x)) - g j) 2 volume)
          atTop (𝓝 0) :=
  exists_smooth_graph_approximation_of_local one_le_two (by simp) hK hU hKU v
    (fun j i d ↦ (hA j i d).of_le (by simp)) (fun j i ↦ (hB j i).continuousOn)
    hu hg huK hgK hw

end

assert_no_sorry DiracSmoothing.exists_smooth_graph_approximation
assert_no_sorry DiracSmoothing.exists_smooth_graph_approximation_of_local
