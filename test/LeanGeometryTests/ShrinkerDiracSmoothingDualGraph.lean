module

import Mathlib.Util.AssertNoSorry
import LeanGeometry.Analysis.DiracSmoothingDualGraph

/-! # Bilinear transpose and graph convergence on a compact subdomain -/

open DiracSmoothing MeasureTheory Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I J D : Type*} [Fintype D] {K U : Set E}

example [Fintype J] (e : D → E) (A : I → J → D → E → ℂ) (B : I → J → E → ℂ)
    (v : J → E → ℂ) (i : I) (x : E) :
    firstOrder e A B v i x =
      ∑ j, ((∑ d, A i j d x * fderiv ℝ (v j) x (e d)) + B i j x * v j x) := rfl

example [Fintype I] (e : D → E) (A : I → J → D → E → ℂ) (B : I → J → E → ℂ)
    (u : I → E → ℂ) (j : J) (x : E) :
    firstOrderTranspose e A B u j x =
      ∑ i, ((∑ d, -A i j d x * fderiv ℝ (u i) x (e d)) +
        (B i j x - ∑ d, fderiv ℝ (A i j d) x (e d)) * u i x) := rfl

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [FiniteDimensional ℝ E] [Fintype I]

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
    ∃ (L : Set E) (w : ℕ → I → E → ℂ), IsCompact L ∧ K ⊆ L ∧ L ⊆ U ∧
      (∀ n i, ContDiff ℝ ∞ (w n i) ∧ HasCompactSupport (w n i) ∧ tsupport (w n i) ⊆ L) ∧
      (∀ i, Tendsto (fun n ↦ eLpNorm (w n i - u i) 2 μ) atTop (𝓝 0)) ∧
      ∀ j, Tendsto (fun n ↦ eLpNorm (firstOrderTranspose e A B (w n) j - g j) 2 μ)
        atTop (𝓝 0) :=
  exists_smooth_transpose_graph_approximation hK hU hKU e hA hB hu hg huK hgK hw

assert_no_sorry DiracSmoothing.firstOrder
assert_no_sorry DiracSmoothing.firstOrderTranspose
assert_no_sorry DiracSmoothing.exists_smooth_transpose_graph_approximation
