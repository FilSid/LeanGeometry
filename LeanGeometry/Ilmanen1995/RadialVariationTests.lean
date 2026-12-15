module

public import LeanGeometry.Ilmanen1995.MaterialSphereFlux
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-! # Layer cake for the primitive of a radial test function -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff ENNReal

namespace ProperImmersedSurfaceSlice

local notation "J" => Ioo (1 : ℝ) 2

private noncomputable def testTail (w : ℝ → ℝ) (u : ℝ) :=
  ∫ t in Ici u ∩ J, w t

private theorem integral_test_closed_cuts {P : Type*} [MeasurableSpace P]
    (μ : Measure P) (ρ : P → ℝ) (hρ : Measurable ρ) (w : ℝ → ℝ) (hw : Continuous w)
    (hMass : μ (ρ ⁻¹' Iio 2) ≠ ⊤) (g : P → ℝ)
    (hg : IntegrableOn g (ρ ⁻¹' Iio 2) μ) :
    IntegrableOn (fun u ↦ w u * (∫ x in {x | ρ x ≤ u}, g x ∂μ))
      (Ioo 1 2) ∧
    (∫ x in ρ ⁻¹' Iio 2, testTail w (ρ x) * g x ∂μ) =
      ∫ u in Ioo 1 2, w u * (∫ x in {x | ρ x ≤ u}, g x ∂μ) := by
  let ν := (volume : Measure ℝ).restrict (Ioo 1 2)
  let η := μ.restrict (ρ ⁻¹' Iio 2)
  let C : Set (ℝ × P) := {z | ρ z.2 ≤ z.1}
  let K (u : ℝ) (x : P) := C.indicator (fun z ↦ w z.1 * g z.2) (u,x)
  have : IsFiniteMeasure η := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hMass⟩
  have hSlope : Integrable w ν :=
    hw.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hC : MeasurableSet C := measurableSet_le (hρ.comp measurable_snd) measurable_fst
  have hProd : Integrable (uncurry K) (ν.prod η) := by
    exact (hSlope.smul_prod hg).indicator hC
  have hLeft (u : ℝ) (hu : u ∈ Ioo 1 2) :
      (∫ x, K u x ∂η) = w u * (∫ x in {x | ρ x ≤ u}, g x ∂μ) := by
    let S := {x | ρ x ≤ u}
    have hS : MeasurableSet S := measurableSet_le hρ measurable_const
    have hSub : S ⊆ ρ ⁻¹' Iio 2 := fun _ hx ↦ hx.trans_lt hu.2
    have hK : (fun x ↦ K u x) = S.indicator (fun x ↦ w u * g x) := by
      funext x
      by_cases hx : x ∈ S
      · simp only [K, indicator_of_mem (show (u,x) ∈ C from hx), indicator_of_mem hx]
      · simp only [K, indicator_of_notMem (show (u,x) ∉ C from hx), indicator_of_notMem hx]
    rw [hK, integral_indicator hS, integral_const_mul, Measure.restrict_restrict_of_subset hSub]
  have hRight (x : P) : (∫ u, K u x ∂ν) = testTail w (ρ x) * g x := by
    let S := Ici (ρ x)
    have hK : (fun u ↦ K u x) = S.indicator (fun u ↦ w u * g x) := by
      funext u
      by_cases hu : u ∈ S
      · simp only [K, indicator_of_mem (show (u,x) ∈ C from hu), indicator_of_mem hu]
      · simp only [K, indicator_of_notMem (show (u,x) ∉ C from hu), indicator_of_notMem hu]
    rw [hK, integral_indicator measurableSet_Ici, integral_mul_const,
      Measure.restrict_restrict measurableSet_Ici, testTail]
  have hEqLeft : (fun u ↦ ∫ x, K u x ∂η) =ᵐ[ν]
      fun u ↦ w u * (∫ x in {x | ρ x ≤ u}, g x ∂μ) :=
    (ae_restrict_mem measurableSet_Ioo).mono hLeft
  refine ⟨hProd.integral_prod_left.congr hEqLeft, ?_⟩
  calc
    _ = ∫ x, (∫ u, K u x ∂ν) ∂η := integral_congr_ae (Eventually.of_forall fun x ↦ (hRight x).symm)
    _ = ∫ u, (∫ x, K u x ∂η) ∂ν := (integral_integral_swap hProd).symm
    _ = _ := integral_congr_ae hEqLeft

private theorem testTail_zero {w : ℝ → ℝ} {t : ℝ} (ht : 2 ≤ t) : testTail w t = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦ (not_lt_of_ge (ht.trans hx.1) hx.2.2).elim

private theorem testTail_one {w : ℝ → ℝ} {t : ℝ} (ht : t ≤ 1) :
    testTail w t = ∫ r in J, w r := by
  rw [testTail,inter_eq_self_of_subset_right (show J ⊆ Ici t from fun _ hr ↦ ht.trans hr.1.le)]

private theorem hasDerivAt_testTail {w : ℝ → ℝ} (hw : Continuous w) (hs : HasCompactSupport w)
    (hJ : tsupport w ⊆ J) (t : ℝ) : HasDerivAt (testTail w) (-w t) t := by
  have hwi : Integrable w := hw.integrable_of_hasCompactSupport hs
  have he (u : ℝ) : testTail w u = ∫ r in Ioi u, w r := by
    rw [testTail, inter_comm, ← Measure.restrict_restrict measurableSet_Ioo,
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun r hr ↦ notMem_support.mp fun h ↦ hr (hJ (subset_tsupport w h))),
      integral_Ici_eq_integral_Ioi]
  have h : testTail w = fun u ↦ ∫ r in u..(2:ℝ), w r := by
    funext u
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' hwi.integrableOn hwi.integrableOn,← he,← he,
      testTail_zero le_rfl, sub_zero]
  rw [h]
  exact intervalIntegral.integral_hasDerivAt_left (hw.intervalIntegrable _ _)
    hw.stronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt

private theorem testTail_contDiff {w : ℝ → ℝ} (hw : Continuous w) (hs : HasCompactSupport w)
    (hJ : tsupport w ⊆ J) : ContDiff ℝ 1 (testTail w) := by
  have h := hasDerivAt_testTail hw hs hJ
  refine contDiff_one_iff_deriv.mpr ⟨fun t ↦ (h t).differentiableAt,?_⟩
  rw [show deriv (testTail w) = -w from funext fun t ↦ (h t).deriv]
  exact hw.neg

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
