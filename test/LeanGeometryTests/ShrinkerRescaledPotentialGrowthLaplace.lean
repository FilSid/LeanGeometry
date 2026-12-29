module

import LeanGeometry.Analysis.RescaledPotentialGrowthLaplace
import Mathlib.Util.AssertNoSorry

open Filter LeanGeometry Real Set Topology MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {F G : X → ℝ}

example {c : ℝ} (hG : Measurable G) (hn : ∀ x, 0 ≤ G x)
    (hF : ∀ v : ℝ, 0 < v → Integrable (fun x ↦ exp (-v * F x)) μ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ A, ∀ x, A ≤ F x + c → |G x / (F x + c) - 1| ≤ ε)
    (v : ℝ) (hv : 0 < v) : Integrable (fun x ↦ exp (-v * G x)) μ :=
  integrable_exp_neg_of_ratio hG hn hF h v hv

example {d : ℕ} {L c : ℝ} (hG : Measurable G)
    (hn : ∀ x, 0 ≤ G x) (hGF : ∀ x, G x ≤ F x)
    (hF : ∀ v : ℝ, 0 < v → Integrable (fun x ↦ exp (-v * F x)) μ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ A, ∀ x, A ≤ F x + c → |G x / (F x + c) - 1| ≤ ε)
    (hl : Tendsto (fun v : ℝ ↦ v ^ d * ∫ x, exp (-v * F x) ∂μ) (𝓝[>] 0) (𝓝 L)) :
    (∀ v : ℝ, 0 < v → Integrable (fun x ↦ exp (-v * G x)) μ) ∧
    Tendsto (fun v : ℝ ↦ v ^ d * ∫ x, exp (-v * G x) ∂μ) (𝓝[>] 0) (𝓝 L) :=
  rescaled_potential_laplace hG hn hGF hF h hl

assert_no_sorry LeanGeometry.integrable_exp_neg_of_ratio
assert_no_sorry LeanGeometry.rescaled_potential_laplace
