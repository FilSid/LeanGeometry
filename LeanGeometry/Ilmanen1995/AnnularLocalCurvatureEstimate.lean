module

public import LeanGeometry.Ilmanen1995.SmoothMaterialLocalCurvatureEstimate
public import LeanGeometry.Ilmanen1995.ProperLocalCurvatureEstimate
import LeanGeometry.Ilmanen1995.EmptyMaterialSurface
import LeanGeometry.Ilmanen1995.MaterialCurvatureField
import LeanGeometry.Ilmanen1995.MaterialKernelCompactMass
import LeanGeometry.Ilmanen1995.RegularBallSphereEdgeInward
import all LeanGeometry.Ilmanen1995.RegularComplementaryCut
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Ilmanen (1995), Theorem 3 on the printed area-ratio interval `[1, R]`

Removes the extra `(0, 1)` radii from the area-ratio supremum in
`SmoothMaterialLocalCurvatureEstimate.lean` and `RelativeLocalCurvatureEstimate.lean`
(Open Question F1 in `roadmap/gmt-and-mcf.md`).

For `R > 1` and `0 < ε ≤ 1`, the layer-cake estimate for the annular weight
`(R - ρ) / ρ` on `1 ≤ ρ < R` only queries sublevel measures `μ {x | ρ x < S}`
at radii `S = R / (u + 1)` with `u ∈ (0, R - 1]`, which lie in `[1, R]`.
Consequently, the printed definition
`D' = sup_{S ∈ [1, R]} μ(F⁻¹(B_S(y))) / (π S²)` suffices everywhere from the
radial absorption through proper cuts, relative exhaustion, extended values,
and smooth material immersions.

The corrected range `0 < ε ≤ 1` is retained (the printed range `ε > 0` fails
on the flat open disk at `R = 2`, `ε = 13`). All previous `(0, R]` theorems
and names are preserved unchanged, and `correctedLocalCurvatureEstimate_of_smoothImmersion`
follows directly from the sharper `[1, R]` result via
`materialImmersionAnnularAreaRatio_le_materialImmersionAreaRatio`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold unitInterval InnerProductSpace

/-! ## Step 1: Annular layer-cake and radial absorption using only `[1, R]` -/

/-- Layer-cake bound for the annular weight `(R - ρ) / ρ` on `{1 ≤ ρ < R}`,
assuming quadratic area control **only** on the printed interval `1 ≤ S ≤ R`. -/
public theorem lintegral_annulus_radial_weight_le_of_Icc {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (ρ : α → ℝ) (hρ : Measurable ρ) {R C : ℝ} (hR : 1 < R)
    (hC : 0 ≤ C) (hArea : ∀ S, 1 ≤ S → S ≤ R → μ {x | ρ x < S} ≤ ENNReal.ofReal (C * S ^ 2)) :
    (∫⁻ x in ρ ⁻¹' Ico 1 R, ENNReal.ofReal ((R - ρ x) / ρ x) ∂μ) ≤
      ENNReal.ofReal (C * R * (R - 1)) := by
  let A := ρ ⁻¹' Ico 1 R
  let f := A.indicator (fun x ↦ (R - ρ x) / ρ x)
  have hA : MeasurableSet A := hρ measurableSet_Ico
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hT : 0 ≤ R - 1 := sub_nonneg.mpr hR.le
  have hf : Measurable f := ((measurable_const.sub hρ).div hρ).indicator hA
  have hfnonneg (x : α) : 0 ≤ f x := by
    by_cases hx : x ∈ A
    · have hx' : 1 ≤ ρ x ∧ ρ x < R := hx
      dsimp only [f]
      rw [indicator_of_mem hx]
      exact div_nonneg (sub_nonneg.mpr hx'.2.le) (zero_le_one.trans hx'.1)
    · simp only [f, indicator_of_notMem hx, le_refl]
  have hfmax (x : α) : f x ≤ R - 1 := by
    by_cases hx : x ∈ A
    · have hx' : 1 ≤ ρ x ∧ ρ x < R := hx
      dsimp only [f]
      rw [indicator_of_mem hx, div_le_iff₀ (zero_lt_one.trans_le hx'.1)]
      nlinarith only [mul_le_mul_of_nonneg_left hx'.1 hRpos.le]
    · simpa only [f, indicator_of_notMem hx] using hT
  let g (u : ℝ) := C * R ^ 2 / (u + 1) ^ 2
  have hLevel (u : ℝ) (hu : 0 < u) :
      μ {x | u < f x} ≤ (Ioc 0 (R - 1)).indicator (fun t ↦ ENNReal.ofReal (g t)) u := by
    by_cases hb : u ≤ R - 1
    · rw [indicator_of_mem (show u ∈ Ioc 0 (R - 1) from ⟨hu, hb⟩)]
      have hup : 0 < u + 1 := by positivity
      have hsubset : {x | u < f x} ⊆ {x | ρ x < R / (u + 1)} := by
        intro x hxu
        change u < f x at hxu
        have hx : x ∈ A := by
          by_contra h
          dsimp only [f] at hxu
          rw [indicator_of_notMem h] at hxu
          exact (not_lt_of_ge hu.le) hxu
        have hx' : 1 ≤ ρ x ∧ ρ x < R := hx
        dsimp only [f] at hxu
        rw [indicator_of_mem hx, lt_div_iff₀ (zero_lt_one.trans_le hx'.1)] at hxu
        change ρ x < R / (u + 1)
        rw [lt_div_iff₀ hup]
        nlinarith only [hxu]
      suffices h : μ {x | ρ x < R / (u + 1)} ≤ ENNReal.ofReal (g u) from
        (measure_mono hsubset).trans h
      have hLower : 1 ≤ R / (u + 1) := by
        rw [one_le_div hup]
        linarith
      have hUpper : R / (u + 1) ≤ R := by
        rw [div_le_iff₀ hup]
        nlinarith only [mul_nonneg hRpos.le hu.le]
      simpa only [g, div_pow, mul_div_assoc] using hArea (R / (u + 1)) hLower hUpper
    · have hEmpty : {x | u < f x} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hb ((le_of_lt hx).trans (hfmax x))
      simp only [hEmpty, measure_empty, zero_le]
  have hIndicator : (fun x ↦ ENNReal.ofReal (f x)) =
      A.indicator (fun x ↦ ENNReal.ofReal ((R - ρ x) / ρ x)) := by
    funext x
    by_cases hx : x ∈ A
    · simp only [f, indicator_of_mem hx]
    · simp only [f, indicator_of_notMem hx, ENNReal.ofReal_zero]
  have hg (u : ℝ) (hu : u ∈ uIcc 0 (R - 1)) :
      HasDerivAt (fun t : ℝ ↦ -(C * R ^ 2) / (t + 1)) (g u) u := by
    rw [uIcc_of_le hT] at hu
    have hup : 0 < u + 1 := by have := hu.1; positivity
    convert (hasDerivAt_const u (-(C * R ^ 2))).div ((hasDerivAt_id u).add_const (1 : ℝ))
      hup.ne' using 1
    · rfl
    · simp only [g, id_eq, zero_mul, mul_one, zero_sub, neg_neg]
  have hgInt : IntervalIntegrable g volume 0 (R - 1) := by
    apply ContinuousOn.intervalIntegrable
    refine continuousOn_const.div ?_ ?_
    · exact ((continuous_id.add continuous_const).pow 2).continuousOn
    · intro u hu
      rw [uIcc_of_le hT] at hu
      have hup : 0 < u + 1 := by have := hu.1; positivity
      exact pow_ne_zero _ hup.ne'
  have hIntegral : (∫ u in 0..(R - 1), g u) = C * R * (R - 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg hgInt]
    rw [sub_add_cancel, zero_add, div_one]
    field_simp [hRpos.ne']
    ring
  change (∫⁻ x in A, ENNReal.ofReal ((R - ρ x) / ρ x) ∂μ) ≤ _
  rw [← lintegral_indicator hA, ← hIndicator,
    lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall hfnonneg) hf.aemeasurable]
  calc
    _ ≤ ∫⁻ u in Ioi 0, (Ioc 0 (R - 1)).indicator (fun t ↦ ENNReal.ofReal (g t)) u := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hLevel u hu
    _ = ∫⁻ u in Ioc 0 (R - 1), ENNReal.ofReal (g u) := by
      rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
    _ = ENNReal.ofReal (C * R * (R - 1)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hgInt.1, ← intervalIntegral.integral_of_le hT, hIntegral]
      exact Eventually.of_forall fun u ↦ div_nonneg (mul_nonneg hC (sq_nonneg _)) (sq_nonneg _)

/-- Integrated radial cutoff error using quadratic area control only on `[1, R]`. -/
public theorem lintegral_radial_cutoff_error_le_of_Icc {P : Type*} [MeasurableSpace P]
    (μ : Measure P) (ρ a : P → ℝ) (hρ : Measurable ρ)
    {R D ε : ℝ} (hR : 1 < R) (hD : 0 ≤ D) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hArea : ∀ S : ℝ, 1 ≤ S → S ≤ R →
      μ {x | ρ x < S} ≤ ENNReal.ofReal (Real.pi * D * S ^ 2)) :
    let A := ρ ⁻¹' Ico 1 R
    (∫⁻ x in A, ENNReal.ofReal
      (4 * (2 * (R - ρ x) / (R - 1) ^ 2) * (a x + (ρ x)⁻¹)) ∂μ) ≤
      ENNReal.ofReal ε * (∫⁻ x in A, ENNReal.ofReal
        (((R - ρ x) / (R - 1)) ^ 2 * (a x) ^ 2) ∂μ) +
        ENNReal.ofReal (24 * Real.pi * D * R ^ 2 / (ε * (R - 1) ^ 2)) := by
  dsimp only
  let A := ρ ⁻¹' Ico 1 R
  let d := R - 1
  let c := 16 / (ε * d ^ 2)
  let b := 8 / d ^ 2
  let q (x : P) : ℝ≥0∞ := ENNReal.ofReal (((R - ρ x) / d) ^ 2 * (a x) ^ 2)
  let w (x : P) : ℝ≥0∞ := ENNReal.ofReal ((R - ρ x) / ρ x)
  have hd : 0 < d := sub_pos.mpr hR
  have hεd : 0 < ε * d ^ 2 := mul_pos hε (sq_pos_of_pos hd)
  have hb₀ : 0 ≤ b := by unfold b; positivity
  have hc₀ : 0 ≤ c := by unfold c; positivity
  have hNm : Measurable w := by unfold w; exact ((measurable_const.sub hρ).div hρ).ennreal_ofReal
  have hpoint (x : P) (hx : x ∈ A) :
      ENNReal.ofReal (4 * (2 * (R - ρ x) / d ^ 2) * (a x + (ρ x)⁻¹)) ≤
        (ENNReal.ofReal b * w x + ENNReal.ofReal c) + ENNReal.ofReal ε * q x := by
    have hρpos : 0 < ρ x := zero_lt_one.trans_le hx.1
    have hs : 0 < R - ρ x := sub_pos.mpr hx.2
    have hφ : 0 < ((R - ρ x) / d) ^ 2 := sq_pos_of_pos (div_pos hs hd)
    have hw : 0 ≤ (R - ρ x) / ρ x := div_nonneg hs.le hρpos.le
    have hEq : 4 * (2 * (R - ρ x) / d ^ 2) ^ 2 / (ε * ((R - ρ x) / d) ^ 2) = c := by
      unfold c
      field_simp [hε.ne', hd.ne', hs.ne']
      ring
    have hYoung := cutoff_curvature_young (mul_pos hε hφ) (2 * (R - ρ x) / d ^ 2) (a x)
    rw [hEq] at hYoung
    have hAlgebra : 4 * (2 * (R - ρ x) / d ^ 2) * (ρ x)⁻¹ = b * ((R - ρ x) / ρ x) := by
      unfold b
      ring
    have hq₀ : 0 ≤ ((R - ρ x) / d) ^ 2 * (a x) ^ 2 := mul_nonneg hφ.le (sq_nonneg _)
    dsimp only [w, q]
    rw [← ENNReal.ofReal_mul hb₀, ← ENNReal.ofReal_mul hε.le,
      ← ENNReal.ofReal_add (mul_nonneg hb₀ hw) hc₀,
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hb₀ hw) hc₀) (mul_nonneg hε.le hq₀)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_add, hAlgebra]
    linarith only [hYoung, mul_assoc ε (((R - ρ x) / d) ^ 2) ((a x) ^ 2)]
  have hAmeas : MeasurableSet A := hρ measurableSet_Ico
  have hI := lintegral_mono_ae (μ := μ.restrict A)
    ((ae_restrict_mem hAmeas).mono hpoint)
  have hTerm : Measurable (fun x ↦ ENNReal.ofReal b * w x) := measurable_const.mul hNm
  have hTerms : Measurable (fun x ↦ ENNReal.ofReal b * w x + ENNReal.ofReal c) :=
    hTerm.add measurable_const
  rw [lintegral_add_left hTerms (fun x ↦ ENNReal.ofReal ε * q x),
    lintegral_add_left hTerm (fun _ ↦ ENNReal.ofReal c), lintegral_const_mul _ hNm,
    lintegral_const, Measure.restrict_apply_univ, lintegral_const_mul' _ q ENNReal.ofReal_ne_top] at hI
  have hwBound : (∫⁻ x in A, w x ∂μ) ≤ ENNReal.ofReal (Real.pi * D * R * d) :=
    lintegral_annulus_radial_weight_le_of_Icc μ ρ hρ hR (mul_nonneg Real.pi_pos.le hD) hArea
  have hMass : μ A ≤ ENNReal.ofReal (Real.pi * D * R ^ 2) :=
    (measure_mono (fun _ (hx : _ ∈ A) ↦ hx.2)).trans (hArea R hR.le le_rfl)
  have hbEq : b * (Real.pi * D * R * d) = 8 * Real.pi * D * R / d := by
    unfold b
    field_simp [hd.ne']
  have hcEq : c * (Real.pi * D * R ^ 2) = 16 * Real.pi * D * R ^ 2 / (ε * d ^ 2) := by
    unfold c
    ring
  have hEpsR : ε ≤ R / d := hε₁.trans ((le_div_iff₀ hd).mpr (by dsimp [d]; linarith))
  have hcost :
      ENNReal.ofReal b * (∫⁻ x in A, w x ∂μ) + ENNReal.ofReal c * μ A ≤
        ENNReal.ofReal (24 * Real.pi * D * R ^ 2 / (ε * d ^ 2)) := calc
    _ ≤ ENNReal.ofReal b * ENNReal.ofReal (Real.pi * D * R * d) +
        ENNReal.ofReal c * ENNReal.ofReal (Real.pi * D * R ^ 2) :=
      add_le_add (mul_le_mul_right hwBound _) (mul_le_mul_right hMass _)
    _ = ENNReal.ofReal (8 * Real.pi * D * R / d + 16 * Real.pi * D * R ^ 2 / (ε * d ^ 2)) := by
      rw [← ENNReal.ofReal_mul hb₀, ← ENNReal.ofReal_mul hc₀, hbEq, hcEq, ENNReal.ofReal_add]
      · positivity
      · positivity
    _ ≤ _ := ENNReal.ofReal_le_ofReal (cutoff_remainder_le hR hD hε hEpsR)
  rw [add_comm] at hI
  exact hI.trans (add_le_add_right hcost _)

/-- Absorb the material annulus error using quadratic area control only on `[1, R]`. -/
public theorem integral_curvature_le_of_radial_absorption_Icc {P : Type*} [MeasurableSpace P]
    (μ : Measure P) (ρ a h : P → ℝ) (hρ : Measurable ρ) (ha : Measurable a)
    (ha₀ : ∀ x, 0 ≤ a x) {R D ε B : ℝ} (hR : 1 < R) (hD : 0 ≤ D)
    (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hArea : ∀ S : ℝ, 1 ≤ S → S ≤ R → μ {x | ρ x < S} ≤ ENNReal.ofReal (Real.pi * D * S ^ 2))
    (hA : IntegrableOn (fun x ↦ (a x) ^ 2) (ρ ⁻¹' Iio R) μ)
    (hH : IntegrableOn (fun x ↦ (h x) ^ 2) (ρ ⁻¹' Iio R) μ)
    (hWeighted : (∫ x in ρ ⁻¹' Iio R, radialCutoff R (ρ x) * (a x) ^ 2 ∂μ) ≤
      (∫ x in ρ ⁻¹' Iio R, radialCutoff R (ρ x) * (h x) ^ 2 ∂μ) + B +
        ∫ x in ρ ⁻¹' Ioo 1 R, 4 * radialCutoffSlope R (ρ x) * (a x + (ρ x)⁻¹) ∂μ) :
    (1 - ε) * (∫ x in ρ ⁻¹' Iio 1, (a x) ^ 2 ∂μ) ≤
      (∫ x in ρ ⁻¹' Iio R, (h x) ^ 2 ∂μ) + B +
        24 * Real.pi * D * R ^ 2 / (ε * (R - 1) ^ 2) := by
  let Z := ρ ⁻¹' Iio R
  let U := ρ ⁻¹' Ioo 1 R
  let V := ρ ⁻¹' Ico 1 R
  let I_in := ρ ⁻¹' Iio 1
  let φ : P → ℝ := fun x ↦ radialCutoff R (ρ x)
  let e : P → ℝ := fun x ↦ 4 * radialCutoffSlope R (ρ x) * (a x + (ρ x)⁻¹)
  let q : P → ℝ := fun x ↦ ((R - ρ x) / (R - 1)) ^ 2 * (a x) ^ 2
  let C := 24 * Real.pi * D * R ^ 2 / (ε * (R - 1) ^ 2)
  have hMass : μ Z ≠ (⊤ : ℝ≥0∞) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hArea R hR.le le_rfl)
  have hWA : IntegrableOn (fun x ↦ φ x * (a x) ^ 2) Z μ :=
    hA.mono' (((measurable_radialCutoff R).comp hρ).aestronglyMeasurable.mul hA.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (radialCutoff_nonneg R (ρ x)) (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _) (radialCutoff_le_one hR _))
  have hWH : IntegrableOn (fun x ↦ φ x * (h x) ^ 2) Z μ :=
    hH.mono' (((measurable_radialCutoff R).comp hρ).aestronglyMeasurable.mul hH.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (radialCutoff_nonneg R (ρ x)) (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _) (radialCutoff_le_one hR _))
  have hφ₀ (f : P → ℝ) : 0 ≤ᵐ[μ.restrict Z] fun x ↦ φ x * (f x) ^ 2 :=
    Eventually.of_forall fun x ↦ mul_nonneg (radialCutoff_nonneg R (ρ x)) (sq_nonneg _)
  have hHmono : (∫ x in Z, φ x * (h x) ^ 2 ∂μ) ≤ ∫ x in Z, (h x) ^ 2 ∂μ :=
    integral_mono_ae hWH hH (Eventually.of_forall fun x ↦
      mul_le_of_le_one_left (sq_nonneg _) (radialCutoff_le_one hR (ρ x)))
  have hInner : (∫ x in I_in, (a x) ^ 2 ∂μ) ≤ ∫ x in Z, φ x * (a x) ^ 2 ∂μ := by
    have hEq : (∫ x in I_in, (a x) ^ 2 ∂μ) = ∫ x in I_in, φ x * (a x) ^ 2 ∂μ := by
      apply setIntegral_congr_fun (hρ measurableSet_Iio)
      intro x hx
      have hle : ρ x ≤ 1 := (show ρ x < 1 from hx).le
      simp [φ, radialCutoff, hle]
    rw [hEq]
    exact setIntegral_mono_set hWA (hφ₀ a) (Eventually.of_forall <| preimage_mono (Iio_subset_Iio hR.le))
  have hError := integrableOn_radialBoundary_area_error μ ρ a hρ ha ha₀ hR hMass hA
  have hError₀ : 0 ≤ᵐ[μ.restrict U] e := by
    filter_upwards [ae_restrict_mem (hρ measurableSet_Ioo : MeasurableSet U)] with x hx
    exact mul_nonneg (mul_nonneg (by norm_num) (radialCutoffSlope_nonneg hx.2.le))
      (add_nonneg (ha₀ x) (inv_nonneg.mpr (zero_lt_one.trans hx.1).le))
  have hEq (x : P) (hx : x ∈ V) : q x = φ x * (a x) ^ 2 := by
    have hlt : ρ x < R := hx.2
    by_cases hle : ρ x ≤ 1
    · have heq : ρ x = 1 := le_antisymm hle hx.1
      simp [q, φ, radialCutoff, heq, (sub_pos.mpr hR).ne']
    · simp [q, φ, radialCutoff, hle, hlt]
  have hQ : (∫⁻ x in V, ENNReal.ofReal (q x) ∂μ) ≤
      ENNReal.ofReal (∫ x in Z, φ x * (a x) ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hWA (hφ₀ a)]
    have heq : (∫⁻ x in V, ENNReal.ofReal (q x) ∂μ) =
        ∫⁻ x in V, ENNReal.ofReal (φ x * (a x) ^ 2) ∂μ :=
      setLIntegral_congr_fun (hρ measurableSet_Ico) fun x hx ↦ congrArg ENNReal.ofReal (hEq x hx)
    rw [heq]
    exact lintegral_mono_set fun _ hx ↦ hx.2
  have hEnn : (∫⁻ x in V, ENNReal.ofReal (e x) ∂μ) ≤
      ENNReal.ofReal ε * (∫⁻ x in V, ENNReal.ofReal (q x) ∂μ) + ENNReal.ofReal C :=
    lintegral_radial_cutoff_error_le_of_Icc μ ρ a hρ hR hD hε hε₁ hArea
  have hErrLe : (∫ x in U, e x ∂μ) ≤ ε * (∫ x in Z, φ x * (a x) ^ 2 ∂μ) + C := by
    have hUE : (∫⁻ x in U, ENNReal.ofReal (e x) ∂μ) ≤ ∫⁻ x in V, ENNReal.ofReal (e x) ∂μ :=
      lintegral_mono_set fun _ hx ↦ ⟨hx.1.le, hx.2⟩
    have hLE := hUE.trans (hEnn.trans (add_le_add (mul_le_mul_right hQ _) le_rfl))
    have hC₀ : 0 ≤ C := by dsimp only [C]; positivity
    have hAE₀ : 0 ≤ ∫ x in Z, φ x * (a x) ^ 2 ∂μ := integral_nonneg_of_ae (hφ₀ a)
    have hεAE₀ := mul_nonneg hε.le hAE₀
    rw [← ofReal_integral_eq_lintegral_ofReal hError hError₀,
      ← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_add hεAE₀ hC₀] at hLE
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hεAE₀ hC₀)).mp hLE
  have hScaled := mul_le_mul_of_nonneg_left hInner (sub_nonneg.mpr hε₁)
  change (∫ x in Z, φ x * (a x) ^ 2 ∂μ) ≤
    (∫ x in Z, φ x * (h x) ^ 2 ∂μ) + B + ∫ x in U, e x ∂μ at hWeighted
  change (1 - ε) * (∫ x in I_in, (a x) ^ 2 ∂μ) ≤ (∫ x in Z, (h x) ^ 2 ∂μ) + B + C
  linarith only [hWeighted, hHmono, hErrLe, hScaled]

/-! ## Step 2: Proper immersed surface slice version on `[1, R]` -/

namespace ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem integrableOn_ball_Icc (S : ProperImmersedSurfaceSlice M E) (y : E)
    {f : M → ℝ} (hf : Continuous f) (R : ℝ) :
    IntegrableOn f (S.position ⁻¹' Metric.ball y R) S.area := by
  let _ := S.area_compact_finite
  have hC := S.proper.isCompact_preimage (isCompact_closedBall y R)
  exact (hf.continuousOn.integrableOn_compact' hC hC.isClosed.measurableSet).mono_set
    (preimage_mono Metric.ball_subset_closedBall)

/-- Annular absorption on a proper immersed material surface using area control
only on `[1, R]`. -/
public theorem sharp_localCurvatureEstimate_of_ae_curvature_bound_Icc
    {S : ProperImmersedSurfaceSlice M E} {y : E}
    (K : S.RadialCoareaKernel y 1) {R D ε g₀ c₀ : ℝ}
    (hR : 1 < R) (hD : 0 ≤ D) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hArea : ∀ s : ℝ, 1 ≤ s → s ≤ R →
      S.area (S.position ⁻¹' Metric.ball y s) ≤ ENNReal.ofReal (Real.pi * D * s ^ 2))
    (hCut : ∀ᵐ u ∂(volume.restrict (Ioo (1 : ℝ) R)),
      (∫ x in S.position ⁻¹' Metric.closedBall y u, S.secondFundamentalSq x ∂S.area) ≤
        (∫ x in S.position ⁻¹' Metric.closedBall y u, ‖S.meanCurvature x‖ ^ 2 ∂S.area) +
          (8 * Real.pi * g₀ - 8 * Real.pi * c₀) +
            4 * ∫ x, S.radialCurvatureMajorant y K.gradient x ∂K.exteriorSlice u) :
    (1 - ε) * (∫ x in S.position ⁻¹' Metric.ball y 1, S.secondFundamentalSq x ∂S.area) ≤
      (∫ x in S.position ⁻¹' Metric.ball y R, ‖S.meanCurvature x‖ ^ 2 ∂S.area) +
        (8 * Real.pi * g₀ - 8 * Real.pi * c₀) + 24 * Real.pi * D * R ^ 2 / (ε * (R - 1) ^ 2) := by
  let ρ (x : M) := ‖S.position x - y‖
  let κ := S.radialCurvatureMajorant y K.gradient
  let a (x : M) := Real.sqrt (S.secondFundamentalSq x)
  let g := K.exteriorJacobian
  have hρ : Measurable ρ := (S.proper.continuous.sub continuous_const).norm.measurable
  have ha : Measurable a := S.continuous_secondFundamentalSq.sqrt.measurable
  have hκ := S.measurable_radialCurvatureMajorant y K.continuous_gradient
  have hg : Measurable g := K.measurable_exteriorJacobian
  have haSq (x : M) : (a x) ^ 2 = S.secondFundamentalSq x := Real.sq_sqrt (S.secondFundamentalSq_nonneg x)
  have hRhoBall (r : ℝ) : ρ ⁻¹' Iio r = S.position ⁻¹' Metric.ball y r := by
    ext x; simp [ρ, Metric.mem_ball, dist_eq_norm]
  have hRhoClosed (r : ℝ) : {x | ρ x ≤ r} = S.position ⁻¹' Metric.closedBall y r := by
    ext x; simp [ρ, Metric.mem_closedBall, dist_eq_norm]
  have hArea' (s : ℝ) (hs₁ : 1 ≤ s) (hsR : s ≤ R) :
      S.area {x | ρ x < s} ≤ ENNReal.ofReal (Real.pi * D * s ^ 2) := by
    change S.area (ρ ⁻¹' Iio s) ≤ _
    rw [hRhoBall]
    exact hArea s hs₁ hsR
  have hA := integrableOn_ball_Icc S y S.continuous_secondFundamentalSq R
  rw [← hRhoBall] at hA
  have hA' : IntegrableOn (fun x ↦ (a x) ^ 2) (ρ ⁻¹' Iio R) S.area := by simpa only [haSq] using hA
  have hH := integrableOn_ball_Icc S y (S.continuous_meanCurvature.norm.pow 2) R
  rw [← hRhoBall] at hH
  have hMass : S.area (ρ ⁻¹' Iio R) ≠ (⊤ : ℝ≥0∞) :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hArea' R hR.le le_rfl)
  have hFb : ∀ᵐ u ∂volume, ∀ᵐ x ∂K.exteriorSlice u, ρ x ∈ Ioo 1 R →
      ENNReal.ofReal (κ x) * g x ≤ ENNReal.ofReal (a x + (ρ x)⁻¹) :=
    Eventually.of_forall fun _ ↦ Eventually.of_forall fun x hx ↦ by
      have hj : g x = ENNReal.ofReal ‖K.gradient x‖ :=
        indicator_of_mem (show x ∈ ρ ⁻¹' Ioi 1 from hx.1) _
      rw [hj]
      exact S.ofReal_radialCurvatureMajorant_mul_gradient_le y K.gradient x
  have hCut' : ∀ᵐ u ∂(volume.restrict (Ioo (1 : ℝ) R)),
      (∫ x in {x | ρ x ≤ u}, (a x) ^ 2 ∂S.area) ≤
        (∫ x in {x | ρ x ≤ u}, ‖S.meanCurvature x‖ ^ 2 ∂S.area) +
          (8 * Real.pi * g₀ - 8 * Real.pi * c₀) + 4 * ∫ x, κ x ∂K.exteriorSlice u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hCut] with u hu hCutU
    rw [hRhoClosed]
    simpa only [haSq] using hCutU
  have hW := integral_weighted_curvature_le_of_regular_cuts
    S.area K.exteriorSlice ρ a (fun x ↦ ‖S.meanCurvature x‖) κ hρ ha hκ
    (fun x ↦ Real.sqrt_nonneg _) (S.radialCurvatureMajorant_nonneg y K.gradient) g hg
    hR hMass hA' hH K.exteriorSlice_support K.exteriorSlice_coarea hFb
    (K.ae_integrable_radialCurvatureMajorant (R := R)) hCut'
  have h := integral_curvature_le_of_radial_absorption_Icc S.area ρ a (fun x ↦ ‖S.meanCurvature x‖)
    hρ ha (fun _ ↦ Real.sqrt_nonneg _) hR hD hε hε₁ hArea' hA' hH hW
  simpa only [haSq, hRhoBall] using h

set_option maxHeartbeats 1300000 in
/-- **Ilmanen (1995), Theorem 3 (eq. (10)) for globally proper material surfaces**
with `0 < ε ≤ 1` and the printed area-ratio interval `1 ≤ s ≤ R`. -/
public theorem sharp_localCurvatureEstimate_Icc
    {M : Type*} {E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : ProperImmersedSurfaceSlice M E) (y : E) {n : ℕ∞ω} (hn : n ≠ 0)
    [IsManifold IP n M] {R D ε : ℝ} (hR : 1 < R) (hD : 0 ≤ D)
    (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hArea : ∀ s : ℝ, 1 ≤ s → s ≤ R →
      S.area (S.position ⁻¹' Metric.ball y s) ≤ ENNReal.ofReal (Real.pi * D * s ^ 2))
    (hSmooth : ∀ j, ContDiffOn ℝ 3 (S.position ∘ S.inverse j) (S.charts j).target)
    (hρ : ContMDiff IP IR n (fun x ↦ ‖S.position x - y‖ ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus n (univ : Set M) ≤ (G : ℕ∞)) :
    (1 - ε) * (∫ x in S.position ⁻¹' Metric.ball y 1, S.secondFundamentalSq x ∂S.area) ≤
      (∫ x in S.position ⁻¹' Metric.ball y R, ‖S.meanCurvature x‖ ^ 2 ∂S.area) +
        (8 * Real.pi * ((G : ℝ) / 2) -
          8 * Real.pi * ((ConnectedComponents.mk '' (S.position ⁻¹' Metric.ball y 1)).ncard : ℝ)) +
        24 * Real.pi * D * R ^ 2 / (ε * (R - 1) ^ 2) := by
  classical
  obtain ⟨K⟩ := S.exists_radialCoareaKernel (y := y) (R := 1) zero_lt_one
  apply sharp_localCurvatureEstimate_of_ae_curvature_bound_Icc K hR hD hε hε₁ hArea
  filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet (Ioo (1 : ℝ) R) from measurableSet_Ioo),
    ae_restrict_of_ae (s := Ioo (1 : ℝ) R) (K.ae_regularBallInputs hn hρ),
    K.ae_integrable_radialCurvatureMajorant (R := R)] with r hr hReg hMajorant
  obtain ⟨hFull, hChart, hLevel⟩ := hReg hr.1
  have hGenus := (materialTwiceCappedGenus_mono (n := n)
    (subset_univ (S.position ⁻¹' Metric.ball y R))).trans hG
  obtain ⟨P, D, F, A, k, path, d, C, EI, EB, mesh, kg, hP, hB, _, hCount, hGcut, hkg, hInt, hCover, hRead, hEq⟩ :=
    S.exists_regularBall_component_curvatureIdentity_exterior y K hn hr.1 hr.2 hFull
      hChart hSmooth hρ hLevel hGenus
  let _ := mesh.finiteBoundarySide C
  let side : EB → C.Triangle × Fin 3 := fun e ↦ mesh.sides.symm (.inr e)
  have hEdge (e : EB) : MapsTo (C.materialEdge (side e)) (Ioo (0 : ℝ) 1) (S.position ⁻¹' Metric.sphere y r) := by
    intro t ht
    have ht' : C.materialEdge (side e) t ∈ ⋃ e : EB, C.materialEdge (side e) '' Ioo (0 : ℝ) 1 :=
      mem_iUnion.mpr ⟨e, mem_image_of_mem (C.materialEdge (side e)) ht⟩
    exact (hCover ▸ ht').1
  have hRead' (e : EB) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      kg (C.materialEdge (side e) t) =
        geodesicCurvature (S.position ∘ C.materialEdge (side e))
          (planarImmersionPathConormal (S.position ∘ C.materialFace (side e).1)
            (coordinateTriangleEdge (side e).2)) t := by
    rw [geodesicCurvature, C.sphereEdge_conormal_eq_inward_radial
      (zero_lt_one.trans hr.1) (side e) (hEdge e) ht]
    exact hRead e t ht
  have hArc := C.nativeBoundaryArclength_eq_exteriorSlice_of_open_cover K hr.1 hFull mesh hCover
  have hDom := C.ae_geodesicCurvature_le_majorant_nativeBoundaryArclength K hr.1 side hEdge kg hkg hRead'
  rw [show C.nativeBoundaryArclength side = K.exteriorSlice r from hArc] at hDom
  have hKg := integral_mono_ae hInt hMajorant hDom
  have hKS : S.position ⁻¹' Metric.sphere y r ⊆ P.carrier := by
    rw [hP]
    exact preimage_mono Metric.sphere_subset_closedBall
  let eB := subsurfaceBoundaryHomeomorph P hKS hB
  have hBcard : Nat.card (ConnectedComponents P.boundary) =
      Nat.card (ConnectedComponents ↥(S.position ⁻¹' Metric.sphere y r)) :=
    Nat.card_congr (connectedComponentsHomeomorph eB).toEquiv
  have hFenchel := K.two_pi_mul_card_components_le_integral_majorant hr.1 hFull hChart hMajorant
  rw [← hBcard] at hFenchel
  let c := Nat.card (ConnectedComponents P.carrier)
  let b := Nat.card (ConnectedComponents P.boundary)
  let g := cappedGenusDefect c b (materialEulerCharacteristic P.carrier)
  let c₀ := (ConnectedComponents.mk '' (S.position ⁻¹' Metric.ball y 1)).ncard
  have hC : (c₀ : ℝ) ≤ (c : ℝ) := by exact_mod_cast hCount
  have hGr : (g : ℝ) ≤ (G : ℝ) / 2 := by
    have h : (g : ℝ) ≤ ((G : ℚ) / 2 : ℚ) := Rat.cast_le.mpr hGcut
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h
  have hC' := mul_le_mul_of_nonneg_left hC (show 0 ≤ 8 * Real.pi by positivity)
  have hG' := mul_le_mul_of_nonneg_left hGr (show 0 ≤ 8 * Real.pi by positivity)
  change (∫ x in P.carrier, S.secondFundamentalSq x ∂S.area) = _ -
    8 * Real.pi * c + 8 * Real.pi * (g : ℝ) + 4 * Real.pi * b + 2 * ∫ x, kg x ∂K.exteriorSlice r at hEq
  rw [← hP]
  linarith only [hEq, hC', hG', hFenchel, hKg]

end ProperImmersedSurfaceSlice

/-! ## Step 3: Relative immersed surface slice version on `[1, R]` -/

namespace RelativeImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {y : E} {R : ℝ} (S : RelativeImmersedSurfaceSlice M E y R)

/-- The printed centered area ratio `D'` from Ilmanen (1995), p. 6, taking the
supremum over the closed interval `1 ≤ s ≤ R`. -/
@[expose] public noncomputable def annularAreaRatio : ℝ≥0∞ :=
  ⨆ s : {s : ℝ // 1 ≤ s ∧ s ≤ R},
    S.area (S.position ⁻¹' Metric.ball y s.val) / ENNReal.ofReal (Real.pi * s.val ^ 2)

/-- The printed `[1, R]` area ratio is bounded above by the `(0, R]` ratio. -/
public theorem annularAreaRatio_le_radialAreaRatio :
    S.annularAreaRatio ≤ S.radialAreaRatio := by
  refine iSup_le fun s ↦ ?_
  exact le_iSup (fun v : {v : ℝ // 0 < v ∧ v ≤ R} ↦
    S.area (S.position ⁻¹' Metric.ball y v.val) / ENNReal.ofReal (Real.pi * v.val ^ 2))
    ⟨s.val, zero_lt_one.trans_le s.2.1, s.2.2⟩

/-- If `annularAreaRatio` is finite, its real value bounds ball areas on `[1, R]`. -/
public theorem area_le_annularAreaRatio_toReal (hD : S.annularAreaRatio ≠ ⊤)
    {s : ℝ} (hs₁ : 1 ≤ s) (hsR : s ≤ R) :
    S.area (S.position ⁻¹' Metric.ball y s) ≤
      ENNReal.ofReal (Real.pi * S.annularAreaRatio.toReal * s ^ 2) := by
  have hs : 0 < s := zero_lt_one.trans_le hs₁
  have hDen : 0 < Real.pi * s ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos hs)
  have h := le_iSup (fun v : {s : ℝ // 1 ≤ s ∧ s ≤ R} ↦
      S.area (S.position ⁻¹' Metric.ball y v.val) / ENNReal.ofReal (Real.pi * v.val ^ 2))
    ⟨s, hs₁, hsR⟩
  have h' := (ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr hDen)
    ENNReal.ofReal_ne_top).mp h
  change S.area (S.position ⁻¹' Metric.ball y s) ≤
    S.annularAreaRatio * ENNReal.ofReal (Real.pi * s ^ 2) at h'
  calc
    _ ≤ S.annularAreaRatio * ENNReal.ofReal (Real.pi * s ^ 2) := h'
    _ = ENNReal.ofReal S.annularAreaRatio.toReal * ENNReal.ofReal (Real.pi * s ^ 2) :=
      congrArg (fun d ↦ d * ENNReal.ofReal (Real.pi * s ^ 2)) (ENNReal.ofReal_toReal hD).symm
    _ = _ := by
      rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      congr 1
      ring

variable [T2Space M] [SecondCountableTopology M] [BorelSpace M] [FiniteDimensional ℝ E]

set_option maxHeartbeats 1200000 in
/-- **Ilmanen (1995), Theorem 3 (eq. (10)) with `0 < ε ≤ 1` and printed `[1, R]`
area control** (finite-energy chart version). -/
public theorem correctedLocalCurvatureEstimate_Icc [IsManifold IP 2 M]
    {D ε : ℝ} {G : ℕ} (hR : 1 < R) (hD : 0 ≤ D) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hImmersionSmooth : ContMDiff IP 𝓘(ℝ, E) 2 S.position)
    (hGenus : materialTwiceCappedGenus 2 (univ : Set M) ≤ (G : ℕ∞))
    (hArea : ∀ s : ℝ, 1 ≤ s → s ≤ R → S.area (S.position ⁻¹' Metric.ball y s) ≤
      ENNReal.ofReal (Real.pi * D * s ^ 2))
    (hH : IntegrableOn (fun x ↦ ‖S.meanCurvature x‖ ^ 2) (S.position ⁻¹' Metric.ball y R) S.area) :
    (1 - ε) * (∫ x in S.position ⁻¹' Metric.ball y 1, S.secondFundamentalSq x ∂S.area) ≤
      (∫ x in S.position ⁻¹' Metric.ball y R, ‖S.meanCurvature x‖ ^ 2 ∂S.area) +
      8 * Real.pi * ((G : ℝ) / 2) -
      8 * Real.pi * (ConnectedComponents.mk '' (S.position ⁻¹' Metric.ball y 1)).ncard +
      24 * Real.pi * D * R ^ 2 / (ε * (R - 1) ^ 2) := by
  have hSq : ContDiff ℝ 2 (fun x : E ↦ ‖x - y‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hρ : ContMDiff IP IR 2 (fun x ↦ ‖S.position x - y‖ ^ 2) :=
    hSq.contMDiff.comp hImmersionSmooth
  apply S.curvatureEstimate_of_innerExhaustion hR hε hH
  intro s hs hsR
  let a := (s + R) / 2
  have hsa : s < a := by dsimp [a]; linarith
  have haR : a < R := by dsimp [a]; linarith
  have h1a := hs.trans hsa
  have ha : 0 ≤ a := (zero_lt_one.trans h1a).le
  let : Nonempty M := ⟨S.inverse 0 (0, 0)⟩
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Plane M
  obtain ⟨T, hT, hCharts, hInverse, hSmooth⟩ := S.exists_properCutGraphSlice ha haR
  have hρT : ContMDiff IP IR 2 (fun x ↦ ‖T.position x - orthogonalInclusion y‖ ^ 2) := by
    rw [hT]
    exact S.contMDiff_graph_sqRadius a (zero_lt_one.trans hR) hρ
  have hAreaT (v : ℝ) (hv₁ : 1 ≤ v) (hvs : v ≤ s) :
      T.area (T.position ⁻¹' Metric.ball (orthogonalInclusion y) v) ≤
        ENNReal.ofReal (Real.pi * D * v ^ 2) := by
    rw [(S.cutGraph_openBall_area_curvature_integrals_eq T hT hCharts hInverse ha
      (hvs.trans_lt hsa)).1]
    exact hArea v hv₁ (hvs.trans hsR.le)
  have hIntInner := S.cutGraph_openBall_area_curvature_integrals_eq T hT hCharts hInverse ha h1a
  have hIntOuter := S.cutGraph_openBall_area_curvature_integrals_eq T hT hCharts hInverse ha hsa
  have h := T.sharp_localCurvatureEstimate_Icc (orthogonalInclusion y) (n := 2)
    (by decide) hs hD hε hε₁ hAreaT hSmooth hρT hGenus
  have hBall := (S.cutGraph_preimages_eq T hT ha h1a.le).1
  rw [hIntInner.2.1, hIntOuter.2.2.1, hBall] at h
  linarith

omit [SecondCountableTopology M] in
/-- On the inner open ball the curvature integral is an ordinary real
integral. Use a proper graph cut strictly between the two radii. -/
public theorem integrableOn_secondFundamentalSq_unit (hR : 1 < R) :
    let B := S.position ⁻¹' Metric.ball y 1
    IntegrableOn S.secondFundamentalSq B S.area ∧
      0 ≤ᵐ[S.area.restrict B] S.secondFundamentalSq := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Plane M
  intro B
  let a := (1 + R) / 2
  have ha : 1 < a := by dsimp [a]; linarith
  have haR : a < R := by dsimp [a]; linarith
  have ha₀ : 0 ≤ a := zero_lt_one.le.trans ha.le
  obtain ⟨T, hT, hCharts, hInverse, _⟩ := S.exists_properCutGraphSlice ha₀ haR
  let : MeasurableSpace (WithLp 2 (E × ℝ)) := borel _
  let : BorelSpace (WithLp 2 (E × ℝ)) := ⟨rfl⟩
  have hInt := T.integrableOn_secondFundamentalSq_of_subset_isCompact
    (Metric.ball_subset_closedBall (x := orthogonalInclusion y) (ε := 1))
    (isCompact_closedBall (orthogonalInclusion y) 1)
  have hEq := S.cutGraph_openBall_area_curvature_integrals_eq T hT hCharts hInverse ha₀ ha
  have hA := (S.cutGraph_curvatures_eqOn T hT hCharts hInverse).2
  have hB : MeasurableSet B := (Metric.isOpen_ball.preimage S.continuous_position).measurableSet
  refine ⟨hEq.2.2.2.1.mp hInt, ?_⟩
  filter_upwards [ae_restrict_mem (μ := S.area) hB] with x hx
  rw [← hA (preimage_mono (Metric.ball_subset_ball ha.le) hx)]
  exact T.secondFundamentalSq_nonneg x

set_option maxHeartbeats 500000 in
/-- **Ilmanen (1995), Theorem 3 (eq. (10)) extended-valued chart version** with
`0 < ε ≤ 1` and the printed area ratio `annularAreaRatio` on `[1, R]`. -/
public theorem correctedLocalCurvatureEstimate_extended_Icc [IsManifold IP 2 M]
    {ε : ℝ} (hR : 1 < R) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hImmersionSmooth : ContMDiff IP 𝓘(ℝ, E) 2 S.position) :
    let B := S.position ⁻¹' Metric.ball y 1
    let B' := S.position ⁻¹' Metric.ball y R
    ENNReal.ofReal (1 - ε) * (∫⁻ x in B, ENNReal.ofReal (S.secondFundamentalSq x) ∂S.area) +
      ENNReal.ofReal (8 * Real.pi * (ConnectedComponents.mk '' B).ncard) ≤
      (∫⁻ x in B', ENNReal.ofReal (‖S.meanCurvature x‖ ^ 2) ∂S.area) +
      ENNReal.ofReal (4 * Real.pi) * ENat.toENNReal (materialTwiceCappedGenus 2 (univ : Set M)) +
      ENNReal.ofReal (24 * Real.pi * R ^ 2 / (ε * (R - 1) ^ 2)) * S.annularAreaRatio := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Plane M
  intro B B'
  let g₂ := materialTwiceCappedGenus 2 (univ : Set M)
  let c := (ConnectedComponents.mk '' B).ncard
  let C := 24 * Real.pi * R ^ 2 / (ε * (R - 1) ^ 2)
  let μ := S.area.restrict B'
  let H₂ (x : M) := ‖S.meanCurvature x‖ ^ 2
  let h₂ := ∫⁻ x, ENNReal.ofReal (H₂ x) ∂μ
  change ENNReal.ofReal (1 - ε) * (∫⁻ x in B, ENNReal.ofReal (S.secondFundamentalSq x) ∂S.area) +
    ENNReal.ofReal (8 * Real.pi * c) ≤ h₂ + ENNReal.ofReal (4 * Real.pi) * ENat.toENNReal g₂ +
      ENNReal.ofReal C * S.annularAreaRatio
  have hC : 0 < C := by
    dsimp only [C]
    have hRp : 0 < R := zero_lt_one.trans hR
    have hR' : 0 < R - 1 := sub_pos.mpr hR
    positivity
  by_cases hInf : h₂ = ⊤
  · simp only [hInf, top_add, le_top]
  by_cases hGInf : g₂ = ⊤
  · have h₄ : ENNReal.ofReal (4 * Real.pi) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
    simp only [hGInf, ENat.toENNReal_top, ENNReal.mul_top h₄, add_top, top_add, le_top]
  by_cases hDInf : S.annularAreaRatio = ⊤
  · simp only [hDInf, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hC), add_top, le_top]
  let G := g₂.toNat
  let D := S.annularAreaRatio.toReal
  have hG : (G : ℕ∞) = g₂ := ENat.natCast_toNat_eq_self.mpr hGInf
  have hCont : Continuous S.meanCurvature :=
    continuous_materialMeanCurvature _ _ _ _ S.inverse_eq S.transitions
      (fun j ↦ (S.smooth j).of_le (by decide)) S.frameIndependent
  have hPos : 0 ≤ᵐ[μ] H₂ := Eventually.of_forall fun _ ↦ sq_nonneg _
  have hH : IntegrableOn H₂ B' S.area :=
    ⟨(hCont.norm.pow 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hPos).2 (lt_top_iff_ne_top.mpr hInf)⟩
  obtain ⟨hA, hAPos⟩ := S.integrableOn_secondFundamentalSq_unit hR
  have h := S.correctedLocalCurvatureEstimate_Icc hR ENNReal.toReal_nonneg hε hε₁
    hImmersionSmooth hG.ge (fun _ hs₁ hsR ↦ S.area_le_annularAreaRatio_toReal hDInf hs₁ hsR) hH
  let lhs := ∫ x in B, S.secondFundamentalSq x ∂S.area
  let rhs := ∫ x in B', H₂ x ∂S.area
  have hDform : 24 * Real.pi * D * R ^ 2 / (ε * (R - 1) ^ 2) = C * D := by
    dsimp only [C]; ring
  have hReal : (1 - ε) * lhs + 8 * Real.pi * c ≤ rhs + (4 * Real.pi) * G + C * D := by
    change (1 - ε) * lhs ≤ rhs + 8 * Real.pi * ((G : ℝ) / 2) - 8 * Real.pi * c +
      24 * Real.pi * D * R ^ 2 / (ε * (R - 1) ^ 2) at h
    rw [hDform] at h
    linarith only [h]
  have hLhs : 0 ≤ lhs := integral_nonneg_of_ae hAPos
  have hRhs : 0 ≤ rhs := integral_nonneg_of_ae hPos
  have hC₀ : 0 ≤ 8 * Real.pi * (c : ℝ) := by positivity
  have hG₀ : 0 ≤ (4 * Real.pi) * (G : ℝ) := by positivity
  have hD₀ : 0 ≤ C * D := mul_nonneg hC.le ENNReal.toReal_nonneg
  have hE := ENNReal.ofReal_le_ofReal hReal
  rw [ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hε₁) hLhs) hC₀,
    ENNReal.ofReal_add (add_nonneg hRhs hG₀) hD₀, ENNReal.ofReal_add hRhs hG₀,
    ENNReal.ofReal_mul (sub_nonneg.mpr hε₁), ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * Real.pi),
    ENNReal.ofReal_mul hC.le] at hE
  have Hfin : ENNReal.ofReal rhs = h₂ := ofReal_integral_eq_lintegral_ofReal hH hPos
  have Afin : ENNReal.ofReal lhs = ∫⁻ x in B, ENNReal.ofReal (S.secondFundamentalSq x) ∂S.area :=
    ofReal_integral_eq_lintegral_ofReal hA hAPos
  rw [Afin, Hfin, ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hDInf,
    ← ENat.toENNReal_coe, hG] at hE
  exact hE

end RelativeImmersedSurfaceSlice

/-! ## Step 4: Smooth material immersion endpoint on `[1, R]` -/

section SmoothMaterialIcc

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The printed area ratio `D'` from Ilmanen (1995), p. 6: supremum of the
normalized material areas of concentric open balls over `1 ≤ s ≤ R`. -/
@[expose] public noncomputable def materialImmersionAnnularAreaRatio
    (F : M → E) (μ : Measure M) (y : E) (R : ℝ) : ℝ≥0∞ :=
  ⨆ s : {s : ℝ // 1 ≤ s ∧ s ≤ R},
    μ (F ⁻¹' Metric.ball y s.val) / ENNReal.ofReal (Real.pi * s.val ^ 2)

omit [TopologicalSpace M] [ChartedSpace Plane M] [InnerProductSpace ℝ E] in
/-- The printed `[1, R]` material area ratio is bounded above by the `(0, R]`
material area ratio. -/
public theorem materialImmersionAnnularAreaRatio_le_materialImmersionAreaRatio
    (F : M → E) (μ : Measure M) (y : E) (R : ℝ) :
    materialImmersionAnnularAreaRatio F μ y R ≤ materialImmersionAreaRatio F μ y R := by
  refine iSup_le fun s ↦ ?_
  exact le_iSup (fun v : {v : ℝ // 0 < v ∧ v ≤ R} ↦
    μ (F ⁻¹' Metric.ball y v.val) / ENNReal.ofReal (Real.pi * v.val ^ 2))
    ⟨s.val, zero_lt_one.trans_le s.2.1, s.2.2⟩

variable [T2Space M] [BorelSpace M] [SecondCountableTopology M] [IsManifold IP ∞ M]
  [FiniteDimensional ℝ E]

omit [SecondCountableTopology M] [FiniteDimensional ℝ E] in
private theorem exists_nativeArea_of_cover_Icc
    (F : M → E) (hF : ContMDiff IP 𝓘(ℝ, E) 3 F)
    (center : ℕ → M) (p : ℕ → Plane → M)
    (hCover : ∀ x, ∃ i, x ∈ (chartAt Plane (center i)).source)
    (hMeas : ∀ i, Measurable (p i))
    (hEq : ∀ i, EqOn (p i) (chartAt Plane (center i)).symm (chartAt Plane (center i)).target) :
    ∃ μ : Measure M, IsFiniteMeasureOnCompacts μ ∧ IsMaterialImmersionArea F μ ∧
      ∀ i, μ.restrict (chartAt Plane (center i)).source =
        (volume.withDensity (coareaAreaDensity (F ∘ p i) (chartAt Plane (center i)).target)).map
          (p i) := by
  let a := fun i ↦ chartAt Plane (center i)
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Plane M
  have ha : (⋃ i, (a i).source) = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr (hCover x)
  have hX (i : ℕ) :
      ContDiffOn ℝ 1 (fun z : ℝ × Plane ↦ F (p i z.2)) (univ ×ˢ (a i).target) := by
    have hP : ContDiffOn ℝ 1 (F ∘ p i) (a i).target :=
      ((contDiffOn_comp_nativeChartInverse F hF (center i)).congr
        (fun _ hz ↦ congrArg F (hEq i hz))).of_le (by decide)
    exact hP.comp contDiff_snd.contDiffOn (fun _ hz ↦ hz.2)
  obtain ⟨μ, _, hChart, hMass⟩ := exists_material_gramArea_kernel_restrict_compactMass
    isOpen_univ a ha (fun i j ↦ (contDiffOn_nativeChartTransition (center i) (center j)).of_le (by decide))
    p hMeas hEq (fun z : ℝ × M ↦ F z.2) hX
  have hRestrict (i : ℕ) := hChart 0 (mem_univ (0 : ℝ)) i
  refine ⟨μ 0, isFiniteMeasureOnCompacts_of_uniform_material_mass hMass (mem_univ _), ?_, hRestrict⟩
  exact isMaterialImmersionArea_of_chart_cover a ha F
    (fun i ↦ (hRestrict i).trans (chartImmersionArea_eq_of_inverse (a i) F (p i) (hEq i)).symm)
    (fun i x ↦ (contDiffOn_nativeChartTransition (center i) x).of_le (by decide))
    (fun x ↦ (contDiffOn_comp_nativeChartInverse F hF x).of_le (by decide))

/-- The material area and both curvature fields of a nonempty proper
immersion into a ball can be read on one relative slice. -/
public theorem exists_relativeSlice_of_smoothImmersion [Nonempty M]
    {y : E} {R : ℝ} (F : M → Metric.ball y R) (hProper : IsProperMap F)
    (hF : ContMDiff IP 𝓘(ℝ, E) 3 (fun x ↦ (F x : E)))
    (hImm : ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun z ↦ (F z : E)) x)) :
    let X : M → E := fun x ↦ (F x : E)
    ∃ S : RelativeImmersedSurfaceSlice M E y R,
      S.position = X ∧ S.area = materialImmersionArea X hF ∧
      S.meanCurvature = materialImmersionMeanCurvature X ∧
      S.secondFundamentalSq = materialImmersionSecondFundamentalSq X := by
  let X : M → E := fun x ↦ (F x : E)
  change ContMDiff IP 𝓘(ℝ, E) 3 X at hF
  change ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) X x) at hImm
  obtain ⟨center, p, hCover, hInv, hMeas, hEq, hTrans, hSmooth, hRank⟩ :=
    exists_countable_nativeMaterialImmersionCharts X hF hImm
  obtain ⟨μ, hμFin, hμ, hμChart⟩ := exists_nativeArea_of_cover_Icc X hF center p hCover hMeas hEq
  let a := fun i ↦ chartAt Plane (center i)
  have hFrame : frame = ⇑(Module.Basis.finTwoProd ℝ) := by
    funext j; fin_cases j <;> simp
  have hLI (i : ℕ) (z : Plane) (hz : z ∈ (a i).target) :
      LinearIndependent ℝ (fun j ↦ fderiv ℝ (X ∘ p i) z (frame j)) := by
    rw [hFrame]
    exact (Module.Basis.finTwoProd ℝ).linearIndependent.map'
      (fderiv ℝ (X ∘ p i) z).toLinearMap (LinearMap.ker_eq_bot.mpr (hRank i z hz))
  let S : RelativeImmersedSurfaceSlice M E y R :=
    { charts := a
      inverse := p
      cover := hCover
      immersion := F
      proper := hProper
      chartSmooth := hInv
      inverseMeasurable := hMeas
      inverse_eq := hEq
      transitions := hTrans
      smooth := hSmooth
      frameIndependent := hLI
      area := μ
      area_compact_finite := hμFin
      area_chart := hμChart }
  have hArea : S.area = materialImmersionArea X hF :=
    hμ.measure_eq (materialImmersionArea_spec X hF)
  have hCoords (x : M) :
      let c := chartAt Plane x
      ContDiffAt ℝ 2 (X ∘ c.symm) (c x) ∧ Injective (fderiv ℝ (X ∘ c.symm) (c x)) := by
    let c := chartAt Plane x
    have hx := c.map_source (mem_chart_source Plane x)
    exact ⟨((contDiffOn_comp_nativeChartInverse X hF x).contDiffAt
      (c.open_target.mem_nhds hx)).of_le (by decide),
      injective_fderiv_comp_nativeChartInverse X hF hImm x hx⟩
  have hH : S.meanCurvature = materialImmersionMeanCurvature X := by
    funext x
    let i := (hCover x).choose
    exact chartMeanCurvatureVector_eq_of_material_chart_overlap (a i) (chartAt Plane x)
      (hEq i) (fun _ _ ↦ rfl) (contDiffOn_nativeChartTransition (center i) x)
      (contDiffOn_nativeChartTransition x (center i)) (F := X)
      ⟨(hCover x).choose_spec, mem_chart_source Plane x⟩ (hCoords x).1 (hCoords x).2
  have hA : S.secondFundamentalSq = materialImmersionSecondFundamentalSq X := by
    funext x
    let i := (hCover x).choose
    exact chartSecondFundamentalSq_eq_of_material_chart_overlap (a i) (chartAt Plane x)
      (hEq i) (fun _ _ ↦ rfl) (contDiffOn_nativeChartTransition (center i) x)
      (contDiffOn_nativeChartTransition x (center i)) (F := X)
      ⟨(hCover x).choose_spec, mem_chart_source Plane x⟩ (hCoords x).1 (hCoords x).2
  exact ⟨S,rfl,hArea,hH,hA⟩

/-- **Ilmanen (1995), Theorem 3 (eq. (10)) with `0 < ε ≤ 1` and the printed
area-ratio interval `[1, R]`** (no `(0, 1)` area-ratio assumption), for a proper
`C^3` immersion `F : M → ball y R` of a possibly empty surface without boundary. -/
public theorem correctedLocalCurvatureEstimate_of_smoothImmersion_Icc
    {y : E} {R ε : ℝ} (F : M → Metric.ball y R) (hProper : IsProperMap F)
    (hF : ContMDiff IP 𝓘(ℝ, E) 3 (fun x ↦ (F x : E)))
    (hImm : ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun z ↦ (F z : E)) x))
    (hR : 1 < R) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let X : M → E := fun x ↦ (F x : E)
    let μ := materialImmersionArea X hF
    let B := X ⁻¹' Metric.ball y 1
    let B' := X ⁻¹' Metric.ball y R
    ENNReal.ofReal (1 - ε) *
        (∫⁻ x in B, ENNReal.ofReal (materialImmersionSecondFundamentalSq X x) ∂μ) +
      ENNReal.ofReal (8 * Real.pi * (ConnectedComponents.mk '' B).ncard) ≤
      (∫⁻ x in B', ENNReal.ofReal (‖materialImmersionMeanCurvature X x‖ ^ 2) ∂μ) +
      ENNReal.ofReal (4 * Real.pi) * ENat.toENNReal (materialTwiceCappedGenus 2 (univ : Set M)) +
      ENNReal.ofReal (24 * Real.pi * R ^ 2 / (ε * (R - 1) ^ 2)) *
        materialImmersionAnnularAreaRatio X μ y R := by
  dsimp only
  let X : M → E := fun x ↦ (F x : E)
  change ContMDiff IP 𝓘(ℝ, E) 3 X at hF
  change ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) X x) at hImm
  cases isEmpty_or_nonempty M with
  | inl h =>
    have hμ : materialImmersionArea X hF = 0 := Measure.eq_zero_of_isEmpty _
    change _ ≤ _ + _ + _ * materialImmersionAnnularAreaRatio X (materialImmersionArea X hF) y R
    simp [hμ, X, materialImmersionAnnularAreaRatio, componentImage_ncard_of_isEmpty,
      materialTwiceCappedGenus_of_isEmpty]
  | inr h =>
    obtain ⟨S,hpos,hArea,hH,hA⟩ := exists_relativeSlice_of_smoothImmersion F hProper hF hImm
    let : IsManifold IP 2 M := IsManifold.of_le (n := ∞) (by simp)
    have hEstimate := S.correctedLocalCurvatureEstimate_extended_Icc hR hε hε₁
      (by rw [hpos]; exact hF.of_le (by decide))
    have hRatio : S.annularAreaRatio =
        materialImmersionAnnularAreaRatio X (materialImmersionArea X hF) y R := by
      change materialImmersionAnnularAreaRatio S.position S.area y R = _
      rw [hArea, hpos]
    rw [hH, hA, hRatio, hArea, hpos] at hEstimate
    exact hEstimate

/-- Explicit recovery of the earlier `(0, R]` smooth-immersion estimate from
the sharper printed `[1, R]` version `correctedLocalCurvatureEstimate_of_smoothImmersion_Icc`. -/
public theorem correctedLocalCurvatureEstimate_of_smoothImmersion_via_Icc
    {y : E} {R ε : ℝ} (F : M → Metric.ball y R) (hProper : IsProperMap F)
    (hF : ContMDiff IP 𝓘(ℝ, E) 3 (fun x ↦ (F x : E)))
    (hImm : ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun z ↦ (F z : E)) x))
    (hR : 1 < R) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let X : M → E := fun x ↦ (F x : E)
    let μ := materialImmersionArea X hF
    let B := X ⁻¹' Metric.ball y 1
    let B' := X ⁻¹' Metric.ball y R
    ENNReal.ofReal (1 - ε) *
        (∫⁻ x in B, ENNReal.ofReal (materialImmersionSecondFundamentalSq X x) ∂μ) +
      ENNReal.ofReal (8 * Real.pi * (ConnectedComponents.mk '' B).ncard) ≤
      (∫⁻ x in B', ENNReal.ofReal (‖materialImmersionMeanCurvature X x‖ ^ 2) ∂μ) +
      ENNReal.ofReal (4 * Real.pi) * ENat.toENNReal (materialTwiceCappedGenus 2 (univ : Set M)) +
      ENNReal.ofReal (24 * Real.pi * R ^ 2 / (ε * (R - 1) ^ 2)) *
        materialImmersionAreaRatio X μ y R := by
  dsimp only
  have h := correctedLocalCurvatureEstimate_of_smoothImmersion_Icc F hProper hF hImm hR hε hε₁
  exact h.trans (add_le_add_right (mul_le_mul_right
    (materialImmersionAnnularAreaRatio_le_materialImmersionAreaRatio _ _ y R) _) _)

end SmoothMaterialIcc

end LeanGeometry.Ilmanen1995
