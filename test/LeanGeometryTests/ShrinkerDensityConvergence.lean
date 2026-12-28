module

import LeanGeometry.Geometry.Kahler.FiberDensityConvergence
import Mathlib.Util.AssertNoSorry

/-! # L¹ remainder of normalized volumes on a coordinate ball -/

open Filter LeanGeometry.Kahler MeasureTheory Set Matrix
open scoped ENNReal Topology ComplexOrder

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {ν : Measure X} {μ : Measure Y} [SigmaFinite μ] {π : X → Y}

example (hπ : Measurable π) {u v : X → ℝ} {g f : Y → ℝ}
    (hu : Measurable u) (h₀ : ∀ᵐ x ∂ν, 0 ≤ u x) (huv : u ≤ᵐ[ν] v)
    (hg : Measurable g) (hf : AEMeasurable f μ) (hg₀ : ∀ᵐ y ∂μ, 0 ≤ g y)
    (hf₀ : ∀ᵐ y ∂μ, 0 ≤ f y)
    (h₁ : (ν.withDensity (fun x ↦ ENNReal.ofReal (u x))).map π =
      μ.withDensity (fun y ↦ ENNReal.ofReal (g y)))
    (h₂ : (ν.withDensity (fun x ↦ ENNReal.ofReal (v x))).map π =
      μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) :
    g ≤ᵐ[μ] f ∧ ∀ K : Set Y, MeasurableSet K →
      eLpNorm (f - g) 1 (μ.restrict K) =
        ∫⁻ x in π ⁻¹' K, ENNReal.ofReal (v x - u x) ∂ν :=
  ae_le_and_eLpNorm_sub_eq_of_map_withDensity hπ hu h₀ huv hg hf hg₀ hf₀ h₁ h₂

example {r d : ℕ} (hπ : Measurable π) {K : Set Y} (hK : MeasurableSet K)
    {β : Y → Matrix (Fin d) (Fin d) ℂ}
    {H : ℕ → X → Matrix (Fin d) (Fin d) ℂ}
    {B : ℕ → X → Matrix (Fin d) (Fin r) ℂ}
    {D : ℕ → X → Matrix (Fin r) (Fin r) ℂ}
    {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j)
    {f : ℕ → Y → ℝ} {g : Y → ℝ} {C : ℝ}
    (hblock : ∀ j, ∀ᵐ x ∂ν, (β (π x)).PosSemidef ∧
      (fromBlocks (H j x) (B j x) (B j x)ᴴ (D j x)).PosSemidef ∧
      (D j x).PosDef ∧ (β (π x) + H j x).trace.re ≤ C)
    (hm : ∀ j, Measurable (fun x ↦ (ε j ^ r)⁻¹ * ((D j x).det.re * (β (π x)).det.re)))
    (hg : Measurable g) (hg₀ : ∀ᵐ y ∂μ, 0 ≤ g y)
    (hf : ∀ j, AEMeasurable (f j) μ) (hf₀ : ∀ j, ∀ᵐ y ∂μ, 0 ≤ f j y)
    (hbase : ∀ j, (ν.withDensity (fun x ↦ ENNReal.ofReal
      ((ε j ^ r)⁻¹ * ((D j x).det.re * (β (π x)).det.re)))).map π =
      μ.withDensity (fun y ↦ ENNReal.ofReal (g y)))
    (hfull : ∀ j, (ν.withDensity (fun x ↦ ENNReal.ofReal
      ((ε j ^ r)⁻¹ * (fromBlocks (β (π x) + H j x) (B j x) (B j x)ᴴ (D j x)).det.re))).map π =
      μ.withDensity (fun y ↦ ENNReal.ofReal (f j y)))
    (hmass : Tendsto (fun j ↦ ∫⁻ x in π ⁻¹' K, ENNReal.ofReal
      ((ε j ^ r)⁻¹ * ((D j x).det.re * (H j x - B j x * (D j x)⁻¹ * (B j x)ᴴ).trace.re)) ∂ν)
      atTop (𝓝 0)) :
    (∀ j, g ≤ᵐ[μ] f j) ∧ Tendsto (fun j ↦ eLpNorm (f j - g) 1 (μ.restrict K)) atTop (𝓝 0) := by
  refine tendsto_eLpNorm_of_schur_mass (w := fun j _ ↦ (ε j ^ r)⁻¹)
    (β := β) (H := H) (B := B) (D := D) (C := C) hπ hK ?_ hm hg hg₀ hf hf₀ hbase hfull hmass
  exact fun j ↦ (hblock j).mono fun _ hx ↦ ⟨inv_nonneg.mpr (pow_nonneg (hε j).le r), hx⟩

assert_no_sorry LeanGeometry.Kahler.ae_le_and_eLpNorm_sub_eq_of_map_withDensity
assert_no_sorry LeanGeometry.Kahler.tendsto_eLpNorm_of_schur_mass
