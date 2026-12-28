module

import LeanGeometry.Geometry.Kahler.FiberDensity
import Mathlib.Util.AssertNoSorry

/-! # Xu–Zhang §3, from log-concavity to the trace of the limiting form -/

open LeanGeometry.Kahler MeasureTheory Filter Set
open scoped Topology ENNReal

example {h : ℝ → ℝ} (hc : ConcaveOn ℝ (Ici 0) h)
    {c : ℝ} (hb : ∀ n : ℕ, c ≤ h n) : MonotoneOn h (Ici 0) :=
  monotoneOn_of_concaveOn_of_nat_lower_bound hc hb

example {h v q : ℝ → ℝ} {b : ℝ}
    (hv : ∀ t ≥ 0, HasDerivAt h (v t) t)
    (hq : ∀ t > 0, HasDerivAt v (-2 * q t) t) (hp : ∀ t > 0, 0 ≤ q t)
    (hb : ∀ t ≥ 0, b ≤ h t) : 0 ≤ v 0 :=
  deriv_nonneg_of_curvature hv hq hp hb le_rfl

-- Normalize by the initial pushforward. All times and all eigenvalues use
-- this same base measure, with no finiteness assumption on its total mass.
example {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace Y] [SigmaCompactSpace Y] {ν : Measure X}
    {π : X → Y} (hπ : Measurable π) [SigmaFinite (ν.map π)]
    {ρ : ℝ → Y → ℝ} {g : Y → ℝ} (h₀ : ρ 0 = 1)
    (hρ : ∀ t ≥ 0, AEMeasurable (ρ t) (ν.map π)) (hg : AEMeasurable g (ν.map π))
    (hp : ∀ᵐ y ∂(ν.map π), 0 < g y)
    (hle : ∀ t ≥ 0, g ≤ᵐ[ν.map π] ρ t)
    (hc : ∀ᵐ y ∂(ν.map π), ConcaveOn ℝ (Ici 0) (fun t ↦ Real.log (ρ t y)))
    (hlim : ∀ K : Set Y, IsCompact K →
      Tendsto (fun t ↦ eLpNorm (ρ t - g) 1 ((ν.map π).restrict K)) atTop (𝓝 0))
    {d : ℕ} {a : X → Fin d → ℝ} (ha : Measurable (fun x ↦ ∏ i, a x i))
    (hb : ∀ᵐ x ∂ν, ∀ i, a x i ∈ Icc (0 : ℝ) 1)
    (hproj : (ν.withDensity (fun x ↦ ENNReal.ofReal (∏ i, a x i))).map π =
      (ν.map π).withDensity (fun y ↦ ENNReal.ofReal (g y))) :
    (∀ s ≥ 0, (ν.map π).withDensity (fun y ↦ ENNReal.ofReal (ρ s y)) = ν.map π) ∧
      (∀ᵐ x ∂ν, (∀ i, a x i = 1) ∧ 2 * (∑ i, a x i) = 2 * d) := by
  have he (s : ℝ) (hs : 0 ≤ s) := withDensity_eq_of_log_concave_of_tendsto
    hρ hg hp hle hc hlim hs
  have hbase := (he 0 le_rfl).symm
  rw [h₀] at hbase
  simp only [Pi.one_apply, ENNReal.ofReal_one] at hbase
  have hbase' := hbase.trans (withDensity_one (μ := ν.map π))
  refine ⟨fun s hs ↦ (he s hs).trans hbase', ?_⟩
  filter_upwards [ae_eq_one_of_map_withDensity_prod_eq hπ ha hb (hproj.trans hbase')] with x hx
  exact ⟨hx, by simp only [hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]⟩

assert_no_sorry LeanGeometry.Kahler.monotoneOn_of_concaveOn_of_nat_lower_bound
assert_no_sorry LeanGeometry.Kahler.deriv_nonneg_of_curvature
assert_no_sorry LeanGeometry.Kahler.withDensity_eq_of_log_concave_of_tendsto
assert_no_sorry LeanGeometry.Kahler.ae_eq_one_of_map_withDensity_prod_eq
