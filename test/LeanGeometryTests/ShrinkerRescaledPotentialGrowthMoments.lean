module

import LeanGeometry.Analysis.RescaledPotentialGrowthMoments
import Mathlib.Util.AssertNoSorry

open Filter LeanGeometry Real Set Topology MeasureTheory

example {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s)
    {P : ℝ → ℝ} (hp : Continuous P) (hm : Antitone (fun t ↦ exp (-2 * a * t) * P t)) :
    (1 - exp (-2 * a * s)) * (exp (-2 * a * s) * P s) ≤
      a * (2 * exp (-2 * a * s) * ∫ t in 0..s, P t) :=
  rescaled_potential_le_primitive ha hs hp hm

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {G : X → ℝ}

example {v : ℝ} (hv : 0 < v) (hg : Measurable G)
    (hn : ∀ x, 0 ≤ G x) (hi : Integrable (fun x ↦ exp (-(v / 2) * G x)) μ) (k : ℕ) :
    Integrable (fun x ↦ G x ^ k * exp (-v * G x)) μ :=
  integrable_pow_mul_exp_neg_of_half hv hg hn hi k

example {S M : ℝ → X → ℝ} {v : ℝ}
    (hv : 0 < v) (hn : ∀ x, 0 ≤ G x)
    (hi : Integrable (fun x ↦ exp (-(v / 2) * G x)) μ)
    (hb : ∀ᶠ s in atTop, Measurable (S s) ∧ Measurable (M s) ∧
      ∀ x, G x ≤ S s x ∧ S s x ≤ M s x)
    (hS : ∀ x, Tendsto (fun s ↦ S s x) atTop (𝓝 (G x)))
    (hM : ∀ x, Tendsto (fun s ↦ M s x) atTop (𝓝 (G x)))
    (hvar : ∀ᶠ s in atTop, v * ((∫ x, exp (-v * M s x) ∂μ) *
        (∫ x, S s x ^ 2 * exp (-v * M s x) ∂μ) -
        (∫ x, S s x * exp (-v * M s x) ∂μ) ^ 2) ≤
        (∫ x, exp (-v * M s x) ∂μ) * ∫ x, S s x * exp (-v * M s x) ∂μ) :
    v * ((∫ x, exp (-v * G x) ∂μ) * (∫ x, G x ^ 2 * exp (-v * G x) ∂μ) -
        (∫ x, G x * exp (-v * G x) ∂μ) ^ 2) ≤
      (∫ x, exp (-v * G x) ∂μ) * ∫ x, G x * exp (-v * G x) ∂μ :=
  rescaled_potential_variance hv hn hi hb hS hM hvar

assert_no_sorry LeanGeometry.rescaled_potential_le_primitive
assert_no_sorry LeanGeometry.integrable_pow_mul_exp_neg_of_half
assert_no_sorry LeanGeometry.rescaled_potential_variance
