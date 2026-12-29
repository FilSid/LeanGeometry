module

import LeanGeometry.Analysis.RescaledPotentialGrowthSaturation
import Mathlib.Util.AssertNoSorry

open Filter LeanGeometry Real Set Topology MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {G : X → ℝ}

example (hg : Measurable G) (hn : ∀ x, 0 ≤ G x)
    (hi : ∀ v : ℝ, 0 < v → Integrable (fun x ↦ exp (-v * G x)) μ)
    (k : ℕ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun u ↦ ∫ x, G x ^ k * exp (-u * G x) ∂μ)
      (-(∫ x, G x ^ (k + 1) * exp (-v * G x) ∂μ)) v :=
  hasDerivAt_laplace_moment hg hn hi k hv

example {d : ℕ} {L : ℝ} (hg : Measurable G)
    (hn : ∀ x, 0 ≤ G x) (hi : ∀ v : ℝ, 0 < v → Integrable (fun x ↦ exp (-v * G x)) μ)
    (hL : 0 < L)
    (hl : Tendsto (fun v : ℝ ↦ v ^ d * ∫ x, exp (-v * G x) ∂μ) (𝓝[>] 0) (𝓝 L))
    (hvar : ∀ v : ℝ, 0 < v → v * ((∫ x, exp (-v * G x) ∂μ) *
        (∫ x, G x ^ 2 * exp (-v * G x) ∂μ) - (∫ x, G x * exp (-v * G x) ∂μ) ^ 2) ≤
        (∫ x, exp (-v * G x) ∂μ) * ∫ x, G x * exp (-v * G x) ∂μ) :
    (∫ x, exp (-G x) ∂μ) ≤ L :=
  rescaled_potential_laplace_le hg hn hi hL hl hvar

assert_no_sorry LeanGeometry.hasDerivAt_laplace_moment
assert_no_sorry LeanGeometry.rescaled_potential_laplace_le
