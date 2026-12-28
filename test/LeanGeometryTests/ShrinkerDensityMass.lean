module

import LeanGeometry.Geometry.Kahler.FiberDensityConvergence
import LeanGeometry.Geometry.Kahler.FiberDensityMass
import Mathlib.Util.AssertNoSorry

/-! # Xu–Zhang Lemma 3.4 from tested transgression to the local L¹ limit -/

open Filter LeanGeometry.Kahler MeasureTheory Set Matrix
open scoped ENNReal Topology ComplexOrder

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {ν : Measure X} {μ : Measure Y} [SigmaFinite μ] {π : X → Y}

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
    {u : ℕ → X → ℝ} {K' : Set Y} (hu : TendstoUniformlyOn u 0 atTop (π ⁻¹' K'))
    {κ : ℕ → Y → Fin (r + 1) → Measure X} {V : ℝ}
    (hcoh : ∀ j y, y ∈ K' → ∀ i, κ j y i univ = ENNReal.ofReal (r.factorial * V))
    (hfiber : ∀ j y, y ∈ K' → ∀ i, ∀ᵐ x ∂κ j y i, π x = y)
    (hε' : Tendsto ε atTop (𝓝 0))
    {χ ψ : Y → ℝ} (hχ : ∀ y, 0 ≤ χ y) (hχK : ∀ y ∈ K, 1 ≤ χ y)
    (hψ : Integrable ψ μ) (hs : ∀ y, y ∉ K' → ψ y = 0) {A : ℝ}
    (htest : ∀ j,
      let T := ν.withDensity (fun x ↦ ENNReal.ofReal
        ((ε j ^ r)⁻¹ * ((D j x).det.re * (H j x - B j x * (D j x)⁻¹ * (B j x)ᴴ).trace.re)))
      Integrable (fun x ↦ χ (π x)) T ∧
        (∫ x, χ (π x) ∂T) = ε j * A + ∫ y, (∑ i, ∫ x, u j x ∂κ j y i) * ψ y ∂μ) :
    (∀ j, g ≤ᵐ[μ] f j) ∧ Tendsto (fun j ↦ eLpNorm (f j - g) 1 (μ.restrict K)) atTop (𝓝 0) := by
  refine tendsto_eLpNorm_of_schur_mass (w := fun j _ ↦ (ε j ^ r)⁻¹)
    (β := β) (H := H) (B := B) (D := D) (C := C) hπ hK ?_ hm hg hg₀ hf hf₀ hbase hfull ?_
  · exact fun j ↦ (hblock j).mono fun _ hx ↦ ⟨inv_nonneg.mpr (pow_nonneg (hε j).le r), hx⟩
  · exact tendsto_lintegral_of_cutoff_transgression hπ hK hu
      (fun j y hy i ↦ (hcoh j y hy i).le) hfiber hε' hχ hχK hψ hs
      (fun j ↦ (htest j).1) (fun j ↦ (htest j).2)

assert_no_sorry LeanGeometry.Kahler.tendstoUniformlyOn_sum_integral_fiber
assert_no_sorry LeanGeometry.Kahler.tendsto_lintegral_of_cutoff_transgression
