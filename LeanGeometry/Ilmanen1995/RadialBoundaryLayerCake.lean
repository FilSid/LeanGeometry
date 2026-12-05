module

public import LeanGeometry.Ilmanen1995.RadialLayerCake
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Radius-variable layer cake for Ilmanen's quadratic cutoff

Weighting the closed cuts by the descending slope of the quadratic profile
gives the same spatial weighting as the profile itself. Using the radius
from the outset gives precisely the weight used in radial coarea.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ENNReal

/-- Magnitude of the derivative of the quadratic cutoff on its open annulus. -/
@[expose] public noncomputable def radialCutoffSlope (R s : ℝ) : ℝ :=
  2 * (R - s) / (R - 1) ^ 2

/-- The radial weight for regular radii is nonnegative. -/
public theorem radialCutoffSlope_nonneg {R s : ℝ} (hs : s ≤ R) :
    0 ≤ radialCutoffSlope R s := by
  unfold radialCutoffSlope
  exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hs)) (sq_nonneg _)

private theorem continuous_radialCutoffSlope (R : ℝ) :
    Continuous (radialCutoffSlope R) := by
  unfold radialCutoffSlope
  fun_prop

private theorem integral_radialCutoffSlope_from {R s : ℝ} (hR : 1 < R) (hs : s ≤ R) :
    (∫ u in s..R, radialCutoffSlope R u) = ((R - s) / (R - 1)) ^ 2 := by
  have hd : R - 1 ≠ 0 := (sub_pos.mpr hR).ne'
  let K : ℝ → ℝ := fun u ↦ -((R - u) / (R - 1)) ^ 2
  have hDiff (u : ℝ) : HasDerivAt K (radialCutoffSlope R u) u := by
    apply (((((hasDerivAt_id u).const_sub R).div_const (R - 1)).pow 2).neg).congr_deriv
    unfold radialCutoffSlope
    dsimp
    field_simp [hd]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
    (fun u _ ↦ (hDiff u).continuousAt.continuousWithinAt) (fun u _ ↦ hDiff u)
    ((continuous_radialCutoffSlope R).intervalIntegrable s R)
  simpa [K] using h

/-- The quadratic cutoff is recovered by integrating the slope over the
radii for which the material point lies in the closed cut. -/
public theorem integral_radialCutoffSlope_closed_tail {R : ℝ} (hR : 1 < R) (s : ℝ) :
    (∫ u in Ioo 1 R ∩ Ici s, radialCutoffSlope R u) = radialCutoff R s := by
  by_cases h₁ : s ≤ 1
  · have hset : Ioo 1 R ∩ Ici s = Ioo 1 R :=
      inter_eq_left.mpr fun _ hu ↦ h₁.trans hu.1.le
    rw [hset, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le,
      integral_radialCutoffSlope_from hR hR.le, radialCutoff, ite_eq_left h₁]
    rw [div_self (sub_pos.mpr hR).ne', one_pow]
  · by_cases h₂ : s < R
    · have hset : Ioo 1 R ∩ Ici s = Ico s R := by
        ext u
        exact ⟨fun h ↦ ⟨h.2,h.1.2⟩, fun h ↦ ⟨⟨(lt_of_not_ge h₁).trans_le h.1,h.2⟩,h.1⟩⟩
      rw [hset, setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le h₂.le,
        integral_radialCutoffSlope_from hR h₂.le, radialCutoff, ite_eq_right h₁, ite_eq_left h₂]
    · have hset : Ioo 1 R ∩ Ici s = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u hu
        exact (not_lt_of_ge ((not_lt.mp h₂).trans hu.2)) hu.1.2
      simp [hset, radialCutoff, h₁, h₂]

/-- The slope integrates to one on the open annulus of radii. -/
public theorem integral_radialCutoffSlope_eq_one {R : ℝ} (hR : 1 < R) :
    (∫ u in Ioo 1 R, radialCutoffSlope R u) = 1 := by
  rw [← inter_eq_left.mpr (show Ioo (1 : ℝ) R ⊆ Ici 1 from fun _ hu ↦ hu.1.le),
    integral_radialCutoffSlope_closed_tail hR]
  simp [radialCutoff]

/-- Real layer cake in the radius variable. The weighted closed-cut energy
is integrable and its integral equals the spatial cutoff-weighted energy.
No finiteness of the material measure away from the outer cut is needed. -/
public theorem integral_radialCutoff_eq_weighted_closed_cuts {P : Type*} [MeasurableSpace P]
    (μ : Measure P) (ρ : P → ℝ) (hρ : Measurable ρ) {R : ℝ} (hR : 1 < R)
    (hMass : μ (ρ ⁻¹' Iio R) ≠ ∞) (g : P → ℝ)
    (hg : IntegrableOn g (ρ ⁻¹' Iio R) μ) :
    IntegrableOn (fun u ↦ radialCutoffSlope R u * (∫ x in {x | ρ x ≤ u}, g x ∂μ))
      (Ioo 1 R) ∧
    (∫ x in ρ ⁻¹' Iio R, radialCutoff R (ρ x) * g x ∂μ) =
      ∫ u in Ioo 1 R, radialCutoffSlope R u * (∫ x in {x | ρ x ≤ u}, g x ∂μ) := by
  let ν := (volume : Measure ℝ).restrict (Ioo 1 R)
  let η := μ.restrict (ρ ⁻¹' Iio R)
  let C : Set (ℝ × P) := {z | ρ z.2 ≤ z.1}
  let K (u : ℝ) (x : P) := C.indicator (fun z ↦ radialCutoffSlope R z.1 * g z.2) (u,x)
  have : IsFiniteMeasure η := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hMass⟩
  have hSlope : Integrable (radialCutoffSlope R) ν :=
    ((continuous_radialCutoffSlope R).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hC : MeasurableSet C := measurableSet_le (hρ.comp measurable_snd) measurable_fst
  have hProd : Integrable (uncurry K) (ν.prod η) := by
    exact (hSlope.smul_prod hg).indicator hC
  have hLeft (u : ℝ) (hu : u ∈ Ioo 1 R) :
      (∫ x, K u x ∂η) = radialCutoffSlope R u * (∫ x in {x | ρ x ≤ u}, g x ∂μ) := by
    let S := {x | ρ x ≤ u}
    have hS : MeasurableSet S := measurableSet_le hρ measurable_const
    have hSub : S ⊆ ρ ⁻¹' Iio R := fun _ hx ↦ hx.trans_lt hu.2
    have hK : (fun x ↦ K u x) = S.indicator (fun x ↦ radialCutoffSlope R u * g x) := by
      funext x
      by_cases hx : x ∈ S
      · simp only [K, indicator_of_mem (show (u,x) ∈ C from hx), indicator_of_mem hx]
      · simp only [K, indicator_of_notMem (show (u,x) ∉ C from hx), indicator_of_notMem hx]
    rw [hK, integral_indicator hS, integral_const_mul, Measure.restrict_restrict_of_subset hSub]
  have hRight (x : P) : (∫ u, K u x ∂ν) = radialCutoff R (ρ x) * g x := by
    let S := Ici (ρ x)
    have hK : (fun u ↦ K u x) = S.indicator (fun u ↦ radialCutoffSlope R u * g x) := by
      funext u
      by_cases hu : u ∈ S
      · simp only [K, indicator_of_mem (show (u,x) ∈ C from hu), indicator_of_mem hu]
      · simp only [K, indicator_of_notMem (show (u,x) ∉ C from hu), indicator_of_notMem hu]
    rw [hK, integral_indicator measurableSet_Ici, integral_mul_const,
      Measure.restrict_restrict measurableSet_Ici, inter_comm, integral_radialCutoffSlope_closed_tail hR]
  have hEqLeft : (fun u ↦ ∫ x, K u x ∂η) =ᵐ[ν]
      fun u ↦ radialCutoffSlope R u * (∫ x in {x | ρ x ≤ u}, g x ∂μ) :=
    (ae_restrict_mem measurableSet_Ioo).mono hLeft
  refine ⟨hProd.integral_prod_left.congr hEqLeft, ?_⟩
  calc
    _ = ∫ x, (∫ u, K u x ∂ν) ∂η := integral_congr_ae (Eventually.of_forall fun x ↦ (hRight x).symm)
    _ = ∫ u, (∫ x, K u x ∂η) ∂ν := (integral_integral_swap hProd).symm
    _ = _ := integral_congr_ae hEqLeft

end LeanGeometry.Ilmanen1995
