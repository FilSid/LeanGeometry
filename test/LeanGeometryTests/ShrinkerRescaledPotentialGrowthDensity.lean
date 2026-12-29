module

import LeanGeometry.Analysis.RescaledPotentialGrowthDensity
import Mathlib.Util.AssertNoSorry

open Filter LeanGeometry MeasureTheory Real Set Topology Matrix
open scoped ComplexOrder

variable {n : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} {F G : X → ℝ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

example {a u v : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hm : Measurable F) (hn : ∀ x, 0 ≤ F x)
    (hi : ∀ t : ℝ, 0 < t → Integrable (fun x ↦ exp (-t * F x)) μ)
    {W A : X → Mat} {B : ℝ → X → Mat} {S : ℝ → X → ℝ}
    (hB : ∀ x, Tendsto (fun s ↦ B s x) atTop (𝓝 (A x)))
    (hS : ∀ x, Tendsto (fun s ↦ S s x) atTop (𝓝 (G x)))
    (hvol : ∀ s : ℝ, 0 ≤ s →
      let c := u + v * exp (-2 * a * s)
      let ρ := fun x ↦ exp (-(u * F x + v * S s x)) *
        (u • W x + v • B s x).det.re / (W x).det.re
      Integrable ρ μ ∧ (∫ x, ρ x ∂μ) = c ^ n * (∫ x, exp (-c * F x) ∂μ) ∧
      ∀ x, 0 ≤ ρ x ∧ ρ x ≤ (u + v) ^ n * exp (-u * F x)) :
    let ρ := fun x ↦ exp (-(u * F x + v * G x)) *
      ((u • W x + v • A x).det.re / (W x).det.re)
    Integrable ρ μ ∧ (∫ x, ρ x ∂μ) = u ^ n * (∫ x, exp (-u * F x) ∂μ) :=
  integral_tilted_density_limit ha hu hm hn hi hB hS hvol

example {W A : X → Mat} {c : ℝ}
    (hW : ∀ x, (W x).PosDef) (hA : ∀ x, (A x).PosSemidef)
    (hle : ∀ x, (W x - A x).PosSemidef) (hG : Measurable G)
    (hn : ∀ x, 0 ≤ G x) (hGF : ∀ x, G x ≤ F x)
    (hF : ∀ v : ℝ, 0 < v → Integrable (fun x ↦ exp (-v * F x)) μ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ M, ∀ x, M ≤ F x + c → |G x / (F x + c) - 1| ≤ ε)
    (hvol : ∀ u ∈ Ioc (0 : ℝ) 1,
      let ρ := fun x ↦ exp (-(u * F x + (1 - u) * G x)) *
        ((u • W x + (1 - u) • A x).det.re / (W x).det.re)
      Integrable ρ μ ∧ (∫ x, ρ x ∂μ) = u ^ n * (∫ x, exp (-u * F x) ∂μ))
    (hvar : ∀ v : ℝ, 0 < v → v * ((∫ x, exp (-v * G x) ∂μ) *
        (∫ x, G x ^ 2 * exp (-v * G x) ∂μ) - (∫ x, G x * exp (-v * G x) ∂μ) ^ 2) ≤
        (∫ x, exp (-v * G x) ∂μ) * ∫ x, G x * exp (-v * G x) ∂μ) :
    ∃ d : ℕ, d ≤ n ∧ ∀ᵐ x ∂μ, Tendsto (fun u : ℝ ↦ u ^ d *
      ((u • W x + (1 - u) • A x).det.re / (W x).det.re) / u ^ n) (𝓝[>] 0) (𝓝 1) :=
  exists_ae_det_ratio_limit hW hA hle hG hn hGF hF h hvol hvar

assert_no_sorry LeanGeometry.integral_tilted_density_limit
assert_no_sorry LeanGeometry.exists_ae_det_ratio_limit
