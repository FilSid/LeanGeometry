module

public import LeanGeometry.Ilmanen1995.RadialCutoff
public import LeanGeometry.Ilmanen1995.RadialLayerCake
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorption supported on the open annulus

The boundary error is supported where `1 < ρ < R`. Young absorption with
parameter one cancels only weighted annular curvature. The curvature on
`ρ < 1` keeps coefficient one, and the nonnegative contribution at `ρ = 1`
can be discarded.
-/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Set Filter
open scoped ENNReal

/-- Young's inequality and the slope of the quadratic cutoff bound the
annular boundary error by the weighted curvature and a constant density. -/
public theorem annular_cutoff_error_le {R s : ℝ} (hR : 1 < R) (hR₂ : R ≤ 2)
    (hs : s ∈ Ioo 1 R) (a : ℝ) :
    4 * (2 * (R - s) / (R - 1) ^ 2) * (a + s⁻¹) ≤
      radialCutoff R s * a ^ 2 + 24 / (R - 1) ^ 2 := by
  let d := R - 1
  have hd : 0 < d := sub_pos.mpr hR
  have hs₀ : 0 < s := zero_lt_one.trans hs.1
  have hgap : 0 < R - s := sub_pos.mpr hs.2
  have hφ : 0 < ((R - s) / d) ^ 2 := sq_pos_of_pos (div_pos hgap hd)
  have hremainder : 4 * (2 * (R - s) / d ^ 2) ^ 2 / ((R - s) / d) ^ 2 = 16 / d ^ 2 := by
    field_simp [hd.ne', hgap.ne']
    ring
  have hYoung := cutoff_curvature_young hφ (2 * (R - s) / d ^ 2) a
  rw [hremainder] at hYoung
  have hratio : (R - s) / s ≤ 1 := (div_le_iff₀ hs₀).mpr (by linarith [hs.1])
  have hradial : 4 * (2 * (R - s) / d ^ 2) * s⁻¹ ≤ 8 / d ^ 2 := by
    calc
      _ = (8 / d ^ 2) * ((R - s) / s) := by ring
      _ ≤ (8 / d ^ 2) * 1 := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = _ := mul_one _
  rw [radialCutoff, ite_eq_right hs.1.not_ge, ite_eq_left hs.2, mul_add]
  change 4 * (2 * (R - s) / d ^ 2) * a + 4 * (2 * (R - s) / d ^ 2) * s⁻¹ ≤
    ((R - s) / d) ^ 2 * a ^ 2 + 24 / d ^ 2
  calc
    _ ≤ (((R - s) / d) ^ 2 * a ^ 2 + 16 / d ^ 2) + 8 / d ^ 2 :=
      add_le_add hYoung hradial
    _ = _ := by ring

/-- A finite-local weighted pre-Young estimate controls the full energy on
the open unit ball. The signed constant `B` can include all topological terms
already established in that estimate. -/
public theorem integral_curvature_le_of_annular_absorption {P : Type*} [MeasurableSpace P]
    (μ : Measure P) (ρ a h : P → ℝ) (hρ : Measurable ρ) (ha : Measurable a)
    (ha₀ : ∀ x, 0 ≤ a x) {R B : ℝ} (hR : 1 < R) (hR₂ : R ≤ 2)
    (hMass : μ (ρ ⁻¹' Iio R) ≠ ∞)
    (hA : IntegrableOn (fun x ↦ (a x) ^ 2) (ρ ⁻¹' Iio R) μ)
    (hH : IntegrableOn (fun x ↦ (h x) ^ 2) (ρ ⁻¹' Iio R) μ)
    (hWeighted : (∫ x in ρ ⁻¹' Iio R, radialCutoff R (ρ x) * (a x) ^ 2 ∂μ) ≤
      (∫ x in ρ ⁻¹' Iio R, radialCutoff R (ρ x) * (h x) ^ 2 ∂μ) + B +
        ∫ x in ρ ⁻¹' Ioo 1 R,
          4 * (2 * (R - ρ x) / (R - 1) ^ 2) * (a x + (ρ x)⁻¹) ∂μ) :
    (∫ x in ρ ⁻¹' Iio 1, (a x) ^ 2 ∂μ) ≤ (∫ x in ρ ⁻¹' Iio R, (h x) ^ 2 ∂μ) + B +
      (24 / (R - 1) ^ 2) * (μ (ρ ⁻¹' Iio R)).toReal := by
  let I := ρ ⁻¹' Iio 1
  let U := ρ ⁻¹' Ioo 1 R
  let Z := ρ ⁻¹' Iio R
  let φ (x : P) := radialCutoff R (ρ x)
  let wA (x : P) := φ x * (a x) ^ 2
  let error (x : P) := 4 * (2 * (R - ρ x) / (R - 1) ^ 2) * (a x + (ρ x)⁻¹)
  let C : ℝ := 24 / (R - 1) ^ 2
  have hI : MeasurableSet I := hρ measurableSet_Iio
  have hU : MeasurableSet U := hρ measurableSet_Ioo
  have hIZ : I ⊆ Z := fun _ hx ↦ lt_trans (show ρ _ < 1 from hx) hR
  have hUZ : U ⊆ Z := fun _ hx ↦ hx.2
  have hdis : Disjoint I U := Set.disjoint_left.mpr fun _ hxI hxU ↦ hxU.1.not_gt hxI
  have hφ : Measurable φ := (measurable_radialCutoff R).comp hρ
  have hφ₀ (x) : 0 ≤ φ x := radialCutoff_nonneg R (ρ x)
  have hφ₁ (x) : φ x ≤ 1 := radialCutoff_le_one hR (ρ x)
  have hφsq (f : P → ℝ) (x : P) : φ x * (f x) ^ 2 ≤ (f x) ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (hφ₁ x)
  have hnorm (f : P → ℝ) (x : P) : ‖φ x * (f x) ^ 2‖ = φ x * (f x) ^ 2 :=
    Real.norm_of_nonneg (mul_nonneg (hφ₀ x) (sq_nonneg _))
  have hWA : IntegrableOn wA Z μ := hA.mono'
    (hφ.aestronglyMeasurable.mul hA.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ (hnorm a x).le.trans (hφsq a x))
  have hWH : IntegrableOn (fun x ↦ φ x * (h x) ^ 2) Z μ := hH.mono'
    (hφ.aestronglyMeasurable.mul hH.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ (hnorm h x).le.trans (hφsq h x))
  have hHmono : (∫ x in Z, φ x * (h x) ^ 2 ∂μ) ≤ ∫ x in Z, (h x) ^ 2 ∂μ :=
    integral_mono_ae hWH hH (Eventually.of_forall (hφsq h))
  have hInner : (∫ x in I, (a x) ^ 2 ∂μ) = ∫ x in I, wA x ∂μ := by
    apply setIntegral_congr_fun hI
    intro x hx
    have hx' : ρ x ≤ 1 := (show ρ x < 1 from hx).le
    simp [wA, φ, radialCutoff, hx']
  have hSplit : (∫ x in I, (a x) ^ 2 ∂μ) + (∫ x in U, wA x ∂μ) ≤ ∫ x in Z, wA x ∂μ := by
    rw [hInner, ← setIntegral_union hdis hU (hWA.mono_set hIZ) (hWA.mono_set hUZ)]
    exact setIntegral_mono_set hWA
      (Eventually.of_forall fun x ↦ mul_nonneg (hφ₀ x) (sq_nonneg _))
      (Eventually.of_forall (union_subset hIZ hUZ))
  have hErr : Measurable error := by
    dsimp only [error]
    exact (measurable_const.mul ((measurable_const.mul (measurable_const.sub hρ)).div_const _)).mul
      (ha.add hρ.inv)
  have hErr₀ (x) (hx : x ∈ U) : 0 ≤ error x := by
    have hx₀ : 0 < ρ x := zero_lt_one.trans hx.1
    have hxR : 0 ≤ R - ρ x := sub_nonneg.mpr hx.2.le
    have hax := ha₀ x
    dsimp only [error]
    positivity
  have hBound (x) (hx : x ∈ U) : error x ≤ wA x + C := annular_cutoff_error_le hR hR₂ hx (a x)
  have hC : IntegrableOn (fun _ : P ↦ C) U μ :=
    integrableOn_const (measure_ne_top_of_subset hUZ hMass)
  have hSum := (hWA.mono_set hUZ).add hC
  have hErrInt : IntegrableOn error U μ := hSum.mono' hErr.aestronglyMeasurable <| by
    filter_upwards [ae_restrict_mem hU] with x hx
    rw [Real.norm_of_nonneg (hErr₀ x hx)]
    exact hBound x hx
  have hErrBound : (∫ x in U, error x ∂μ) ≤ (∫ x in U, wA x ∂μ) + C * (μ Z).toReal := by
    have hIntegral : (∫ x in U, error x ∂μ) ≤ ∫ x in U, wA x + C ∂μ := by
      simpa only [Pi.add_apply] using setIntegral_mono_on hErrInt hSum hU hBound
    rw [integral_add (hWA.mono_set hUZ) hC, setIntegral_const, smul_eq_mul,
      mul_comm (μ.real U)] at hIntegral
    have hC₀ : 0 ≤ C := by dsimp only [C]; positivity
    exact hIntegral.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (measureReal_mono hUZ hMass) hC₀))
  change (∫ x in Z, wA x ∂μ) ≤
    (∫ x in Z, φ x * (h x) ^ 2 ∂μ) + B + (∫ x in U, error x ∂μ) at hWeighted
  change (∫ x in I, (a x) ^ 2 ∂μ) ≤ (∫ x in Z, (h x) ^ 2 ∂μ) + B + C * (μ Z).toReal
  linarith only [hSplit, hHmono, hErrBound, hWeighted]

end LeanGeometry.Ilmanen1995
