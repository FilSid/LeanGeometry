module

public import LeanGeometry.Ilmanen1995.RadialBoundaryLayerCake
public import LeanGeometry.Ilmanen1995.RadialBoundaryCoarea
public import LeanGeometry.Ilmanen1995.AnnularAbsorption
public import LeanGeometry.Ilmanen1995.RadialAbsorption
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weighted slice estimate before Young absorption

The signed boundary Gauss–Bonnet identity, genus and component comparisons,
and Fenchel's bound are stated on each regular material cut. All area and
boundary terms below use material measures.
-/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory Set
open scoped ENNReal

/-- The Gauss equation, signed boundary Gauss–Bonnet, and Fenchel give the
closed-cut estimate with the exact topological correction. The last two
nonnegative length contributions are controlled by total ambient curvature. -/
public theorem integral_sq_curvature_le_of_cut_gaussBonnet
    {P : Type*} [MeasurableSpace P] (μ length : Measure P) (S : Set P)
    (a h K kg κ : P → ℝ) (c g b c₀ g₀ : ℝ)
    (hA : IntegrableOn (fun x ↦ (a x) ^ 2) S μ) (hH : IntegrableOn (fun x ↦ (h x) ^ 2) S μ)
    (hkg : Integrable kg length) (hκ : Integrable κ length)
    (hGauss : ∀ᵐ x ∂μ.restrict S, (h x) ^ 2 - (a x) ^ 2 = 2 * K x)
    (hGB : (∫ x in S, K x ∂μ) + (∫ x, kg x ∂length) = 2 * Real.pi * (2 * c - 2 * g - b))
    (hFenchel : 2 * Real.pi * b ≤ ∫ x, κ x ∂length)
    (hBoundary : ∀ᵐ x ∂length, kg x ≤ κ x) (hc : c₀ ≤ c) (hg : g ≤ g₀) :
    (∫ x in S, (a x) ^ 2 ∂μ) ≤ (∫ x in S, (h x) ^ 2 ∂μ) +
      (8 * Real.pi * g₀ - 8 * Real.pi * c₀) + 4 * (∫ x, κ x ∂length) := by
  have hEq : (∫ x in S, (h x) ^ 2 ∂μ) - (∫ x in S, (a x) ^ 2 ∂μ) =
      2 * (∫ x in S, K x ∂μ) := by
    rw [← integral_sub hH hA, ← integral_const_mul]
    exact integral_congr_ae hGauss
  have hkgκ := integral_mono_ae hkg hκ hBoundary
  have hC := mul_le_mul_of_nonneg_left hc (show 0 ≤ 8 * Real.pi by positivity)
  have hG := mul_le_mul_of_nonneg_left hg (show 0 ≤ 8 * Real.pi by positivity)
  linarith only [hEq, hGB, hFenchel, hkgκ, hC, hG]

/-- The coarea control of the boundary term with the exact real-valued
annulus weight used in (14). Inner endpoints contribute no spurious area
term on a level where the radial function may have an atom. -/
public theorem integral_radialBoundary_curvature_le_open_annulus {P : Type*} [MeasurableSpace P]
    (μ : Measure P) (slice : ℝ → Measure P) (ρ a κ : P → ℝ) (hρ : Measurable ρ)
    (ha : Measurable a) (hκ : Measurable κ) (ha₀ : ∀ x, 0 ≤ a x) (hκ₀ : ∀ x, 0 ≤ κ x)
    (g : P → ℝ≥0∞) (hg : Measurable g) {R : ℝ}
    (hSupport : ∀ u, (slice u).restrict (ρ ⁻¹' {u}) = slice u)
    (hCoarea : ∀ W : P → ℝ≥0∞, Measurable W →
      Measurable (fun u ↦ ∫⁻ x, W x ∂slice u) ∧
      (∫⁻ x, W x * g x ∂μ) = ∫⁻ u : ℝ, ∫⁻ x, W x ∂slice u)
    (hFiber : ∀ᵐ u ∂volume, ∀ᵐ x ∂slice u, ρ x ∈ Ioo 1 R →
      ENNReal.ofReal (κ x) * g x ≤ ENNReal.ofReal (a x + (ρ x)⁻¹))
    (hκInt : ∀ᵐ u ∂(volume.restrict (Ioo 1 R)), Integrable κ (slice u))
    (hError : IntegrableOn (fun x ↦ 4 * radialCutoffSlope R (ρ x) * (a x + (ρ x)⁻¹))
      (ρ ⁻¹' Ioo 1 R) μ) :
    let L := fun u ↦ 4 * radialCutoffSlope R u * (∫ x, κ x ∂slice u)
    IntegrableOn L (Ioo 1 R) ∧
      (∫ u in Ioo 1 R, L u) ≤
        ∫ x in ρ ⁻¹' Ioo 1 R, 4 * radialCutoffSlope R (ρ x) * (a x + (ρ x)⁻¹) ∂μ := by
  let S := Ioo (1 : ℝ) R
  let ν := (volume : Measure ℝ).restrict S
  let A := ρ ⁻¹' S
  let w : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (4 * radialCutoffSlope R u)
  let K : ℝ → ℝ≥0∞ := fun u ↦ ∫⁻ x, ENNReal.ofReal (κ x) ∂slice u
  let L : ℝ → ℝ := fun u ↦ 4 * radialCutoffSlope R u * (∫ x, κ x ∂slice u)
  let E : P → ℝ := fun x ↦ 4 * radialCutoffSlope R (ρ x) * (a x + (ρ x)⁻¹)
  have hw : Measurable w := by unfold w radialCutoffSlope; fun_prop
  have hK : Measurable K := (hCoarea _ hκ.ennreal_ofReal).1
  have hA : MeasurableSet A := hρ measurableSet_Ioo
  have hEnn := lintegral_weighted_fiber_curvature_le μ slice ρ hρ (fun x ↦ ENNReal.ofReal (κ x)) g
    (fun x ↦ ENNReal.ofReal (a x + (ρ x)⁻¹)) hκ.ennreal_ofReal hg
    ((ha.add hρ.inv).ennreal_ofReal) measurableSet_Ioo w hw hSupport
    (fun W hW ↦ (hCoarea W hW).2) hFiber
  have h0 (u : ℝ) (hu : u ∈ S) : 0 ≤ 4 * radialCutoffSlope R u :=
    mul_nonneg (by norm_num) (radialCutoffSlope_nonneg hu.2.le)
  have hError₀ : 0 ≤ᵐ[μ.restrict A] E := (ae_restrict_mem hA).mono fun x hx ↦
    mul_nonneg (h0 (ρ x) hx) (add_nonneg (ha₀ x) (inv_nonneg.mpr (zero_lt_one.trans hx.1).le))
  have hRhs : (∫⁻ x in A, w (ρ x) * ENNReal.ofReal (a x + (ρ x)⁻¹) ∂μ) =
      ENNReal.ofReal (∫ x in A, E x ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hError hError₀]
    apply setLIntegral_congr_fun hA
    intro x hx
    exact (ENNReal.ofReal_mul (h0 (ρ x) hx)).symm
  have hκnn (u : ℝ) : 0 ≤ ∫ x, κ x ∂slice u := integral_nonneg hκ₀
  have hL₀ : 0 ≤ᵐ[ν] L := (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ mul_nonneg (h0 u hu) (hκnn u)
  have hKL : (fun u ↦ ENNReal.ofReal (L u)) =ᵐ[ν] fun u ↦ w u * K u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hκInt] with u hu hi
    dsimp only [L, w, K]
    rw [ENNReal.ofReal_mul (h0 u hu), ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hκ₀)]
  have hLm : AEStronglyMeasurable L ν := by
    apply ((hw.mul hK).ennreal_toReal).aestronglyMeasurable.congr
    filter_upwards [hKL, hL₀] with u hu hnn
    change (w u * K u).toReal = L u
    rw [← hu, ENNReal.toReal_ofReal hnn]
  have hLe : (∫⁻ u, ENNReal.ofReal (L u) ∂ν) ≤ ENNReal.ofReal (∫ x in A, E x ∂μ) := by
    rw [lintegral_congr_ae hKL, ← hRhs]
    exact hEnn
  have hInt : Integrable L ν :=
    ⟨hLm, (hasFiniteIntegral_iff_ofReal hL₀).mpr (hLe.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hInt, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hL₀] at hLe
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLe
  simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hL₀),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hError₀)] using hReal

private theorem integrableOn_radialCutoff_mul_sq {P : Type*} [MeasurableSpace P]
    {μ : Measure P} (ρ : P → ℝ) (hρ : Measurable ρ) (f : P → ℝ) {R : ℝ} (hR : 1 < R)
    (hf : IntegrableOn (fun x ↦ (f x) ^ 2) (ρ ⁻¹' Iio R) μ) :
    IntegrableOn (fun x ↦ radialCutoff R (ρ x) * (f x) ^ 2) (ρ ⁻¹' Iio R) μ :=
  hf.mono' (((measurable_radialCutoff R).comp hρ).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (radialCutoff_nonneg R (ρ x)) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (radialCutoff_le_one hR _))

/-- The radial coarea error is integrable on the open transition annulus
using finite outer area and square-integrability of the second fundamental
form. This holds for every outer radius larger than one. -/
public theorem integrableOn_radialBoundary_area_error {P : Type*} [MeasurableSpace P]
    (μ : Measure P) (ρ a : P → ℝ) (hρ : Measurable ρ) (ha : Measurable a)
    (ha₀ : ∀ x, 0 ≤ a x) {R : ℝ} (hR : 1 < R)
    (hMass : μ (ρ ⁻¹' Iio R) ≠ ∞)
    (hA : IntegrableOn (fun x ↦ (a x) ^ 2) (ρ ⁻¹' Iio R) μ) :
    IntegrableOn (fun x ↦ 4 * radialCutoffSlope R (ρ x) * (a x + (ρ x)⁻¹))
      (ρ ⁻¹' Ioo 1 R) μ := by
  let U := ρ ⁻¹' Ioo 1 R
  let c := 2 / (R - 1)
  let q := fun x ↦ 4 * radialCutoffSlope R (ρ x) * (a x + (ρ x)⁻¹)
  have hU : MeasurableSet U := hρ measurableSet_Ioo
  have hSub : U ⊆ ρ ⁻¹' Iio R := fun _ hx ↦ hx.2
  have hConst : IntegrableOn (fun _ : P ↦ 4 * c ^ 2 + 4 * c) U μ :=
    integrableOn_const (measure_ne_top_of_subset hSub hMass)
  have hMajor := (hA.mono_set hSub).add hConst
  apply hMajor.mono'
  · have hMeas : Measurable q := by
      unfold q radialCutoffSlope
      exact (measurable_const.mul ((measurable_const.mul (measurable_const.sub hρ)).div_const _)).mul
        (ha.add hρ.inv)
    exact hMeas.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hU] with x hx
    have hGap : 0 < R - 1 := sub_pos.mpr hR
    have hSlope₀ := radialCutoffSlope_nonneg hx.2.le
    have hSlope : radialCutoffSlope R (ρ x) ≤ c := by
      unfold radialCutoffSlope c
      have hNum : 2 * (R - ρ x) ≤ 2 * (R - 1) := by linarith [hx.1]
      calc
        2 * (R - ρ x) / (R - 1) ^ 2 ≤ 2 * (R - 1) / (R - 1) ^ 2 :=
          div_le_div_of_nonneg_right hNum (sq_nonneg _)
        _ = 2 / (R - 1) := by field_simp [hGap.ne']
    have hρ₀ : 0 < ρ x := zero_lt_one.trans hx.1
    have hInv : (ρ x)⁻¹ ≤ 1 := (inv_le_one₀ hρ₀).2 hx.1.le
    have hE₀ : 0 ≤ q x :=
      mul_nonneg (mul_nonneg (by norm_num) hSlope₀) (add_nonneg (ha₀ x) (inv_nonneg.mpr hρ₀.le))
    rw [Real.norm_of_nonneg hE₀]
    have hYoung := cutoff_curvature_young (by norm_num : (0 : ℝ) < 1) (radialCutoffSlope R (ρ x)) (a x)
    have hSq := pow_le_pow_left₀ hSlope₀ hSlope 2
    have hRad := mul_le_mul hInv hSlope hSlope₀ zero_le_one
    change q x ≤ (a x) ^ 2 + (4 * c ^ 2 + 4 * c)
    unfold q
    nlinarith only [hYoung, hSq, hRad]

/-- Integrating the regular closed-cut inequality and applying radial coarea
gives the exact weighted estimate before Young absorption. The signed
constant on all regular cuts survives because the slope has integral one. -/
public theorem integral_weighted_curvature_le_of_regular_cuts {P : Type*} [MeasurableSpace P]
    (μ : Measure P) (slice : ℝ → Measure P) (ρ a h κ : P → ℝ)
    (hρ : Measurable ρ) (ha : Measurable a) (hκ : Measurable κ)
    (ha₀ : ∀ x, 0 ≤ a x) (hκ₀ : ∀ x, 0 ≤ κ x)
    (g : P → ℝ≥0∞) (hg : Measurable g) {R B : ℝ} (hR : 1 < R)
    (hMass : μ (ρ ⁻¹' Iio R) ≠ ∞)
    (hA : IntegrableOn (fun x ↦ (a x) ^ 2) (ρ ⁻¹' Iio R) μ)
    (hH : IntegrableOn (fun x ↦ (h x) ^ 2) (ρ ⁻¹' Iio R) μ)
    (hSupport : ∀ u, (slice u).restrict (ρ ⁻¹' {u}) = slice u)
    (hCoarea : ∀ W : P → ℝ≥0∞, Measurable W →
      Measurable (fun u ↦ ∫⁻ x, W x ∂slice u) ∧
      (∫⁻ x, W x * g x ∂μ) = ∫⁻ u : ℝ, ∫⁻ x, W x ∂slice u)
    (hFiber : ∀ᵐ u ∂volume, ∀ᵐ x ∂slice u, ρ x ∈ Ioo 1 R →
      ENNReal.ofReal (κ x) * g x ≤ ENNReal.ofReal (a x + (ρ x)⁻¹))
    (hκInt : ∀ᵐ u ∂(volume.restrict (Ioo 1 R)), Integrable κ (slice u))
    (hCut : ∀ᵐ u ∂(volume.restrict (Ioo 1 R)),
      (∫ x in {x | ρ x ≤ u}, (a x) ^ 2 ∂μ) ≤ (∫ x in {x | ρ x ≤ u}, (h x) ^ 2 ∂μ)
        + B + 4 * (∫ x, κ x ∂slice u)) :
    (∫ x in ρ ⁻¹' Iio R, radialCutoff R (ρ x) * (a x) ^ 2 ∂μ) ≤
      (∫ x in ρ ⁻¹' Iio R, radialCutoff R (ρ x) * (h x) ^ 2 ∂μ) + B +
        ∫ x in ρ ⁻¹' Ioo 1 R, 4 * radialCutoffSlope R (ρ x) * (a x + (ρ x)⁻¹) ∂μ := by
  let S := Ioo (1 : ℝ) R
  let A := ρ ⁻¹' Iio R
  let α := fun u ↦ radialCutoffSlope R u * (∫ x in {x | ρ x ≤ u}, (a x) ^ 2 ∂μ)
  let η := fun u ↦ radialCutoffSlope R u * (∫ x in {x | ρ x ≤ u}, (h x) ^ 2 ∂μ)
  let C := fun u ↦ radialCutoffSlope R u * B
  let L := fun u ↦ 4 * radialCutoffSlope R u * (∫ x, κ x ∂slice u)
  have hError := integrableOn_radialBoundary_area_error μ ρ a hρ ha ha₀ hR hMass hA
  obtain ⟨hα, hαEq⟩ := integral_radialCutoff_eq_weighted_closed_cuts μ ρ hρ hR hMass _ hA
  obtain ⟨hη, hηEq⟩ := integral_radialCutoff_eq_weighted_closed_cuts μ ρ hρ hR hMass _ hH
  obtain ⟨hL, hLbound⟩ := integral_radialBoundary_curvature_le_open_annulus μ slice ρ a κ
    hρ ha hκ ha₀ hκ₀ g hg hSupport hCoarea hFiber hκInt hError
  have hC : IntegrableOn C S := by
    have hh : Continuous C := by unfold C radialCutoffSlope; fun_prop
    exact hh.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hCeq : (∫ u in S, C u) = B := by
    unfold C S
    rw [integral_mul_const, integral_radialCutoffSlope_eq_one hR, one_mul]
  have hη' : IntegrableOn η S := hη
  have hL' : IntegrableOn L S := hL
  have hMono : (∫ u in S, α u) ≤ ∫ u in S, ((η + C) + L) u := by
    apply integral_mono_ae hα ((hη'.add hC).add hL')
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hCut] with u hu hcut
    exact (mul_le_mul_of_nonneg_left hcut (radialCutoffSlope_nonneg hu.2.le)).trans_eq (by
      dsimp only [Pi.add_apply, η, C, L]
      ring)
  have hSplit : (∫ u in S, ((η + C) + L) u) = (∫ u in S, η u) + B + ∫ u in S, L u := by
    calc
      _ = (∫ u in S, (η + C) u) + ∫ u in S, L u := integral_add (hη'.add hC) hL'
      _ = ((∫ u in S, η u) + ∫ u in S, C u) + ∫ u in S, L u :=
        congrArg (fun z ↦ z + ∫ u in S, L u) (integral_add hη' hC)
      _ = _ := by rw [hCeq]
  rw [hSplit] at hMono
  have hηEq' : (∫ x in A, radialCutoff R (ρ x) * (h x) ^ 2 ∂μ) = ∫ u in S, η u := hηEq
  rw [hηEq']
  exact hαEq.le.trans (hMono.trans (add_le_add le_rfl hLbound))

/-- Absorb the material annulus error with the exact constant of (10).
The signed topological term is represented by `B` and the parameter lies
in the range `0 < ε ≤ 1`. -/
public theorem integral_curvature_le_of_radial_absorption {P : Type*} [MeasurableSpace P]
    (μ : Measure P) (ρ a h : P → ℝ) (hρ : Measurable ρ) (ha : Measurable a)
    (ha₀ : ∀ x, 0 ≤ a x) {R D ε B : ℝ} (hR : 1 < R) (hD : 0 ≤ D)
    (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hArea : ∀ S : ℝ, 0 < S → S ≤ R → μ {x | ρ x < S} ≤ ENNReal.ofReal (Real.pi * D * S ^ 2))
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
  let I := ρ ⁻¹' Iio 1
  let φ : P → ℝ := fun x ↦ radialCutoff R (ρ x)
  let e : P → ℝ := fun x ↦ 4 * radialCutoffSlope R (ρ x) * (a x + (ρ x)⁻¹)
  let q : P → ℝ := fun x ↦ ((R - ρ x) / (R - 1)) ^ 2 * (a x) ^ 2
  let C := 24 * Real.pi * D * R ^ 2 / (ε * (R - 1) ^ 2)
  have hMass : μ Z ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hArea R (zero_lt_one.trans hR) le_rfl)
  have hWA := integrableOn_radialCutoff_mul_sq ρ hρ a hR hA
  have hWH := integrableOn_radialCutoff_mul_sq ρ hρ h hR hH
  have hφ₀ (f : P → ℝ) : 0 ≤ᵐ[μ.restrict Z] fun x ↦ φ x * (f x) ^ 2 :=
    Eventually.of_forall fun x ↦ mul_nonneg (radialCutoff_nonneg R (ρ x)) (sq_nonneg _)
  have hHmono : (∫ x in Z, φ x * (h x) ^ 2 ∂μ) ≤ ∫ x in Z, (h x) ^ 2 ∂μ :=
    integral_mono_ae hWH hH (Eventually.of_forall fun x ↦
      mul_le_of_le_one_left (sq_nonneg _) (radialCutoff_le_one hR (ρ x)))
  have hInner : (∫ x in I, (a x) ^ 2 ∂μ) ≤ ∫ x in Z, φ x * (a x) ^ 2 ∂μ := by
    have hEq : (∫ x in I, (a x) ^ 2 ∂μ) = ∫ x in I, φ x * (a x) ^ 2 ∂μ := by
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
    lintegral_radial_cutoff_error_le μ ρ a hρ hR hD hε hε₁ hArea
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
  change (1 - ε) * (∫ x in I, (a x) ^ 2 ∂μ) ≤ (∫ x in Z, (h x) ^ 2 ∂μ) + B + C
  linarith only [hWeighted, hHmono, hErrLe, hScaled]

end LeanGeometry.Ilmanen1995
