module

public import LeanGeometry.Ilmanen1995.RadialAbsorption
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Positivity

/-! # Radial boundary curvature and weighted material coarea

The curvature factor on the regular fibers is controlled after multiplication
by the induced radial gradient. Coarea transfers this estimate to the cutoff
error integrated against material area, counting every sheet separately.
-/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Set
open scoped ENNReal

/-- A bound on curvature times the coarea Jacobian holding for almost every
fiber, and almost everywhere for its length measure, controls the weighted
fiber integral. Exceptional fibers do not require a pointwise area estimate. -/
public theorem lintegral_weighted_fiber_curvature_le {P : Type*} [MeasurableSpace P]
    (μ : Measure P) (slice : ℝ → Measure P) (ρ : P → ℝ) (hρ : Measurable ρ)
    (κ g B : P → ℝ≥0∞) (hκ : Measurable κ) (hg : Measurable g) (hB : Measurable B)
    {S : Set ℝ} (hS : MeasurableSet S) (w : ℝ → ℝ≥0∞) (hw : Measurable w)
    (hSupport : ∀ u, (slice u).restrict (ρ ⁻¹' {u}) = slice u)
    (hCoarea : ∀ W : P → ℝ≥0∞, Measurable W →
      (∫⁻ x, W x * g x ∂μ) = ∫⁻ u : ℝ, ∫⁻ x, W x ∂slice u)
    (hFiber : ∀ᵐ u ∂volume, ∀ᵐ x ∂slice u, ρ x ∈ S → κ x * g x ≤ B x) :
    (∫⁻ u in S, w u * (∫⁻ x, κ x ∂slice u)) ≤
      ∫⁻ x in ρ ⁻¹' S, w (ρ x) * B x ∂μ := by
  let A : Set P := ρ ⁻¹' S
  let C : Set P := A ∩ {x | B x < κ x * g x}
  have hA : MeasurableSet A := hρ hS
  have hC : MeasurableSet C := hA.inter (measurableSet_lt hB (hκ.mul hg))
  let I : P → ℝ≥0∞ := C.indicator (fun _ ↦ 1)
  have hI : Measurable I := measurable_const.indicator hC
  have hZero : (∫⁻ x, I x * g x ∂μ) = 0 := by
    rw [hCoarea I hI]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hFiber] with u hu
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hu] with x hx
    have hxC : x ∉ C := fun h ↦ (not_lt_of_ge (hx h.1)) h.2
    exact indicator_of_notMem hxC _
  have hμ : ∀ᵐ x ∂μ, x ∈ A → κ x * g x ≤ B x := by
    filter_upwards [(lintegral_eq_zero_iff (hI.mul hg)).mp hZero] with x hx hxA
    by_contra! hbad
    have hmem : x ∈ C := ⟨hxA, hbad⟩
    change C.indicator (fun _ : P ↦ (1 : ℝ≥0∞)) x * g x = 0 at hx
    rw [indicator_of_mem hmem, one_mul] at hx
    rw [hx, mul_zero] at hbad
    exact not_lt_of_ge zero_le hbad
  let W : P → ℝ≥0∞ := fun x ↦ S.indicator w (ρ x) * κ x
  have hW : Measurable W := ((hw.indicator hS).comp hρ).mul hκ
  have hSlice (u : ℝ) : (∫⁻ x, W x ∂slice u) =
      S.indicator (fun r ↦ w r * (∫⁻ x, κ x ∂slice r)) u := by
    have hs : ∀ᵐ x ∂slice u, ρ x = u := by
      rw [← hSupport u]
      exact ae_restrict_mem (hρ (measurableSet_singleton u))
    calc
      _ = ∫⁻ x, S.indicator w u * κ x ∂slice u := by
        apply lintegral_congr_ae
        filter_upwards [hs] with x hx
        simp only [W, hx]
      _ = _ := by
        rw [lintegral_const_mul _ hκ]
        by_cases hu : u ∈ S <;> simp [hu]
  rw [← lintegral_indicator hS, ← lintegral_indicator hA]
  calc
    _ = ∫⁻ u, ∫⁻ x, W x ∂slice u := lintegral_congr fun u ↦ (hSlice u).symm
    _ = ∫⁻ x, W x * g x ∂μ := (hCoarea W hW).symm
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hμ] with x hx
      by_cases hxA : x ∈ A
      · rw [indicator_of_mem hxA]
        have hxS : ρ x ∈ S := hxA
        dsimp only [W]
        rw [indicator_of_mem hxS, mul_assoc]
        exact mul_le_mul_right (hx hxA) _
      · have hn : ρ x ∉ S := hxA
        simp [W, hn, hxA]

/-- The weighted boundary-curvature error in (14), using the quadratic
radial cutoff on `[1,R)`. The a.e. fiber estimate is the pointwise
inequality (13) after bounding normal curvature by the full second
fundamental form norm. -/
public theorem lintegral_radial_boundary_curvature_le {P : Type*} [MeasurableSpace P]
    (μ : Measure P) (slice : ℝ → Measure P) (ρ a : P → ℝ) (hρ : Measurable ρ) (ha : Measurable a)
    (κ g : P → ℝ≥0∞) (hκ : Measurable κ) (hg : Measurable g) {R : ℝ}
    (hSupport : ∀ u, (slice u).restrict (ρ ⁻¹' {u}) = slice u)
    (hCoarea : ∀ W : P → ℝ≥0∞, Measurable W →
      (∫⁻ x, W x * g x ∂μ) = ∫⁻ u : ℝ, ∫⁻ x, W x ∂slice u)
    (hFiber : ∀ᵐ u ∂volume, ∀ᵐ x ∂slice u, ρ x ∈ Ico 1 R →
      κ x * g x ≤ ENNReal.ofReal (a x + (ρ x)⁻¹)) :
    (∫⁻ u in Ico 1 R, ENNReal.ofReal (4 * (2 * (R - u) / (R - 1) ^ 2)) *
        (∫⁻ x, κ x ∂slice u)) ≤
      ∫⁻ x in ρ ⁻¹' Ico 1 R, ENNReal.ofReal
        (4 * (2 * (R - ρ x) / (R - 1) ^ 2) * (a x + (ρ x)⁻¹)) ∂μ := by
  let w : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (4 * (2 * (R - u) / (R - 1) ^ 2))
  have hw : Measurable w := by dsimp [w]; fun_prop
  have h := lintegral_weighted_fiber_curvature_le μ slice ρ hρ κ g
    (fun x ↦ ENNReal.ofReal (a x + (ρ x)⁻¹)) hκ hg
    ((ha.add hρ.inv).ennreal_ofReal) measurableSet_Ico w hw hSupport hCoarea hFiber
  refine h.trans_eq (setLIntegral_congr_fun (hρ measurableSet_Ico) fun x hx ↦ ?_)
  have hxR : ρ x ≤ R := hx.2.le
  exact (ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * (2 * (R - ρ x) / (R - 1) ^ 2))).symm

/-- Absorb the weighted normal curvature term from the boundary fibers
using Young's inequality and the quadratic area growth bound. -/
public theorem lintegral_radial_boundary_curvature_absorb {P : Type*} [MeasurableSpace P]
    (μ : Measure P) (slice : ℝ → Measure P) (ρ a : P → ℝ) (hρ : Measurable ρ) (ha : Measurable a)
    (κ g : P → ℝ≥0∞) (hκ : Measurable κ) (hg : Measurable g)
    {R D ε : ℝ} (hR : 1 < R) (hD : 0 ≤ D) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hSupport : ∀ u, (slice u).restrict (ρ ⁻¹' {u}) = slice u)
    (hCoarea : ∀ W : P → ℝ≥0∞, Measurable W →
      (∫⁻ x, W x * g x ∂μ) = ∫⁻ u : ℝ, ∫⁻ x, W x ∂slice u)
    (hFiber : ∀ᵐ u ∂volume, ∀ᵐ x ∂slice u, ρ x ∈ Ico 1 R →
      κ x * g x ≤ ENNReal.ofReal (a x + (ρ x)⁻¹))
    (hArea : ∀ S : ℝ, 0 < S → S ≤ R →
      μ {x | ρ x < S} ≤ ENNReal.ofReal (Real.pi * D * S ^ 2)) :
    (∫⁻ u in Ico 1 R, ENNReal.ofReal (4 * (2 * (R - u) / (R - 1) ^ 2)) *
      (∫⁻ x, κ x ∂slice u)) ≤
      ENNReal.ofReal ε * (∫⁻ x in ρ ⁻¹' Ico 1 R, ENNReal.ofReal
        (((R - ρ x) / (R - 1)) ^ 2 * (a x) ^ 2) ∂μ) +
        ENNReal.ofReal (24 * Real.pi * D * R ^ 2 / (ε * (R - 1) ^ 2)) :=
  (lintegral_radial_boundary_curvature_le μ slice ρ a hρ ha κ g hκ hg hSupport hCoarea hFiber).trans
    (lintegral_radial_cutoff_error_le μ ρ a hρ hR hD hε hε₁ hArea)

end LeanGeometry.Ilmanen1995
