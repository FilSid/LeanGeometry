module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Stokes on a coordinate triangle

The two orders of Fubini on a triangular region integrate the two partial
derivatives along line segments. The fundamental theorem of calculus on each
segment leaves the three oriented boundary integrals.
-/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Set
open scoped ContDiff BigOperators

local notation "Plane" => ℝ × ℝ
local notation "asForm" => ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)

/-- The closed positively ordered triangle with vertices `(0,0)`, `(1,0)`, `(0,1)`. -/
@[expose] public def standardCoordinateTriangle : Set Plane :=
  {z | z.1 ∈ Icc 0 1 ∧ z.2 ∈ Icc 0 (1 - z.1)}

public theorem isCompact_standardCoordinateTriangle : IsCompact standardCoordinateTriangle := by
  have hClosed : IsClosed standardCoordinateTriangle :=
    (isClosed_Icc.preimage continuous_fst).inter ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd (continuous_const.sub continuous_fst)))
  have hBox : IsCompact (Icc ((0, 0) : Plane) (1, 1)) := isCompact_Icc
  apply hBox.of_isClosed_subset hClosed
  intro z hz
  rcases hz with ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩
  exact ⟨⟨hx₀, hy₀⟩, ⟨hx₁, by linarith⟩⟩

private theorem standardCoordinateTriangle_swap (x y : ℝ) :
    (y, x) ∈ standardCoordinateTriangle ↔ (x, y) ∈ standardCoordinateTriangle := by
  change (0 ≤ y ∧ y ≤ 1) ∧ (0 ≤ x ∧ x ≤ 1 - y) ↔
    (0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ y ∧ y ≤ 1 - x)
  constructor
  · rintro ⟨⟨hy₀, hy₁⟩, ⟨hx₀, hx₁⟩⟩
    exact ⟨⟨hx₀, by linarith⟩, ⟨hy₀, by linarith⟩⟩
  · rintro ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩
    exact ⟨⟨hy₀, by linarith⟩, ⟨hx₀, by linarith⟩⟩

private theorem integral_triangle_indicator_slice (f : Plane → ℝ) (x : ℝ) :
    (∫ y, standardCoordinateTriangle.indicator f (x, y)) =
      (Icc (0 : ℝ) 1).indicator (fun x ↦ ∫ y in (0 : ℝ)..1 - x, f (x, y)) x := by
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · have hxb : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    rw [indicator_of_mem hx, intervalIntegral.integral_of_le hxb,
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae (Filter.Eventually.of_forall _)
    intro y
    by_cases hy : y ∈ Icc 0 (1 - x)
    · rw [indicator_of_mem (show (x, y) ∈ standardCoordinateTriangle from ⟨hx, hy⟩),
        indicator_of_mem hy]
    · rw [indicator_of_notMem (fun h : (x, y) ∈ standardCoordinateTriangle ↦ hy h.2),
        indicator_of_notMem hy]
  · rw [indicator_of_notMem hx]
    apply integral_eq_zero_of_ae
    exact Filter.Eventually.of_forall
      (fun y ↦ indicator_of_notMem (fun h : (x, y) ∈ standardCoordinateTriangle ↦ hx h.1) f)

private theorem integral_triangle_indicator_slice_symm (f : Plane → ℝ) (y : ℝ) :
    (∫ x, standardCoordinateTriangle.indicator f (x, y)) =
      (Icc (0 : ℝ) 1).indicator (fun y ↦ ∫ x in (0 : ℝ)..1 - y, f (x, y)) y := by
  calc
    _ = ∫ x, standardCoordinateTriangle.indicator (fun z ↦ f z.swap) (y, x) := by
      apply integral_congr_ae (Filter.Eventually.of_forall _)
      intro x
      by_cases h : (x, y) ∈ standardCoordinateTriangle
      · rw [indicator_of_mem h, indicator_of_mem ((standardCoordinateTriangle_swap x y).mpr h)]
        rfl
      · rw [indicator_of_notMem h, indicator_of_notMem (mt (standardCoordinateTriangle_swap x y).mp h)]
    _ = _ := integral_triangle_indicator_slice (fun z ↦ f z.swap) y

/-- Fubini along vertical sections of the standard triangle. -/
public theorem integral_standardCoordinateTriangle_eq_iterated (f : Plane → ℝ)
    (hf : IntegrableOn f standardCoordinateTriangle) :
    (∫ z in standardCoordinateTriangle, f z) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1 - x, f (x, y) := by
  have hD := isCompact_standardCoordinateTriangle.isClosed.measurableSet
  rw [← integral_indicator hD, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
  have hf' := (integrable_indicator_iff hD).mpr hf
  rw [Measure.volume_eq_prod ℝ ℝ, integral_prod _ hf']
  exact integral_congr_ae (Filter.Eventually.of_forall (integral_triangle_indicator_slice f))

/-- Fubini along horizontal sections of the standard triangle. -/
public theorem integral_standardCoordinateTriangle_eq_iterated_symm (f : Plane → ℝ)
    (hf : IntegrableOn f standardCoordinateTriangle) :
    (∫ z in standardCoordinateTriangle, f z) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1 - y, f (x, y) := by
  have hD := isCompact_standardCoordinateTriangle.isClosed.measurableSet
  rw [← integral_indicator hD, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
  have hf' := (integrable_indicator_iff hD).mpr hf
  rw [Measure.volume_eq_prod ℝ ℝ, integral_prod_symm _ hf']
  exact integral_congr_ae (Filter.Eventually.of_forall (integral_triangle_indicator_slice_symm f))

private theorem integral_triangle_partial_fst (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) :
    (∫ z in standardCoordinateTriangle, fderiv ℝ f z (1, 0)) =
      ∫ y in (0 : ℝ)..1, f (1 - y, y) - f (0, y) := by
  have hD : Continuous (fun z ↦ fderiv ℝ f z (1, 0)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [integral_standardCoordinateTriangle_eq_iterated_symm _
    (hD.continuousOn.integrableOn_compact isCompact_standardCoordinateTriangle)]
  apply intervalIntegral.integral_congr
  intro y _
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ f (x, y))
    (f' := fun x ↦ fderiv ℝ f (x, y) (1, 0)) ?_ ?_
  · intro x _
    exact ((hf.differentiable (by simp) (x, y)).hasFDerivAt).comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  · exact (hD.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _

private theorem integral_triangle_partial_snd (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) :
    (∫ z in standardCoordinateTriangle, fderiv ℝ f z (0, 1)) =
      ∫ x in (0 : ℝ)..1, f (x, 1 - x) - f (x, 0) := by
  have hD : Continuous (fun z ↦ fderiv ℝ f z (0, 1)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [integral_standardCoordinateTriangle_eq_iterated _
    (hD.continuousOn.integrableOn_compact isCompact_standardCoordinateTriangle)]
  apply intervalIntegral.integral_congr
  intro x _
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ f (x, y))
    (f' := fun y ↦ fderiv ℝ f (x, y) (0, 1)) ?_ ?_
  · intro y _
    exact ((hf.differentiable (by simp) (x, y)).hasFDerivAt).comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  · exact (hD.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _

/-- Green's identity on the closed standard triangle. The two scalar functions
are the coefficients of `dx` and `dy`. -/
public theorem integral_triangle_green (f g : Plane → ℝ) (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) :
    (∫ z in standardCoordinateTriangle, fderiv ℝ g z (1, 0) - fderiv ℝ f z (0, 1)) =
      (∫ t in (0 : ℝ)..1, f (t, 0)) +
      (∫ t in (0 : ℝ)..1, g (1 - t, t) - f (1 - t, t)) -
      (∫ t in (0 : ℝ)..1, g (0, t)) := by
  have hDg : Continuous (fun z ↦ fderiv ℝ g z (1, 0)) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDf : Continuous (fun z ↦ fderiv ℝ f z (0, 1)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [integral_sub (hDg.continuousOn.integrableOn_compact isCompact_standardCoordinateTriangle)
    (hDf.continuousOn.integrableOn_compact isCompact_standardCoordinateTriangle),
    integral_triangle_partial_fst g hg, integral_triangle_partial_snd f hf]
  have hc₁ : Continuous (fun t : ℝ ↦ g (1 - t, t)) :=
    hg.continuous.comp ((continuous_const.sub continuous_id).prodMk continuous_id)
  have hc₂ : Continuous (fun t : ℝ ↦ g (0, t)) :=
    hg.continuous.comp (continuous_const.prodMk continuous_id)
  have hc₃ : Continuous (fun t : ℝ ↦ f (t, 1 - t)) :=
    hf.continuous.comp (continuous_id.prodMk (continuous_const.sub continuous_id))
  have hc₄ : Continuous (fun t : ℝ ↦ f (t, 0)) :=
    hf.continuous.comp (continuous_id.prodMk continuous_const)
  have hc₅ : Continuous (fun t : ℝ ↦ f (1 - t, t)) :=
    hf.continuous.comp ((continuous_const.sub continuous_id).prodMk continuous_id)
  have hFlip : (∫ t in (0 : ℝ)..1, f (1 - t, t)) = ∫ t in (0 : ℝ)..1, f (t, 1 - t) := by
    simpa only [sub_sub_cancel, sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
        (fun t ↦ f (t, 1 - t)) 1)
  rw [intervalIntegral.integral_sub (hc₁.intervalIntegrable 0 1) (hc₂.intervalIntegrable 0 1),
    intervalIntegral.integral_sub (hc₃.intervalIntegrable 0 1) (hc₄.intervalIntegrable 0 1),
    intervalIntegral.integral_sub (hc₁.intervalIntegrable 0 1) (hc₅.intervalIntegrable 0 1), hFlip]
  abel

/-- Stokes on the standard triangle with the bottom, diagonal and left sides
traversed in the positive boundary order. -/
public theorem integral_extDeriv_plane_oneForm_standardCoordinateTriangle
    (w : Plane → Plane →L[ℝ] ℝ) (hw : ContDiff ℝ 1 w) :
    (∫ z in standardCoordinateTriangle, extDeriv (fun z ↦ asForm (w z)) z ![(1, 0), (0, 1)]) =
      (∫ t in (0 : ℝ)..1, w (t, 0) (1, 0)) +
      (∫ t in (0 : ℝ)..1, w (1 - t, t) (-1, 1)) +
      (∫ t in (0 : ℝ)..1, w (0, 1 - t) (0, -1)) := by
  let f : Plane → ℝ := fun z ↦ w z (1, 0)
  let g : Plane → ℝ := fun z ↦ w z (0, 1)
  have hf : ContDiff ℝ 1 f := hw.clm_apply contDiff_const
  have hg : ContDiff ℝ 1 g := hw.clm_apply contDiff_const
  have hInterior : (∫ z in standardCoordinateTriangle,
      extDeriv (fun z ↦ asForm (w z)) z ![(1, 0), (0, 1)]) =
      ∫ z in standardCoordinateTriangle, fderiv ℝ g z (1, 0) - fderiv ℝ f z (0, 1) := by
    apply setIntegral_congr_fun isCompact_standardCoordinateTriangle.isClosed.measurableSet
    intro z _
    have hform : DifferentiableAt ℝ (fun z ↦ asForm (w z)) z :=
      let I : (Plane →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (Plane [⋀^Fin 1]→L[ℝ] ℝ) := asForm
      I.toContinuousLinearEquiv.differentiableAt.comp z (hw.differentiable (by simp) z)
    dsimp only
    rw [extDeriv_apply hform]
    let v : Fin 2 → Plane := ![(1, 0), (0, 1)]
    change (∑ i : Fin 2, (-1 : ℤ) ^ i.val •
      fderiv ℝ (fun z ↦ asForm (w z) (i.removeNth v)) z (v i)) = _
    simp only [Fin.sum_univ_two]
    change (1 : ℤ) • fderiv ℝ g z (1, 0) + (-1 : ℤ) • fderiv ℝ f z (0, 1) = _
    rw [one_smul, neg_one_smul, sub_eq_add_neg]
  rw [hInterior, integral_triangle_green f g hf hg]
  have hDiag (t : ℝ) : w (1 - t, t) (-1, 1) = g (1 - t, t) - f (1 - t, t) := by
    rw [show ((-1, 1) : Plane) = (0, 1) - (1, 0) by norm_num, map_sub]
  have hLeft (t : ℝ) : w (0, 1 - t) (0, -1) = -g (0, 1 - t) := by
    rw [show ((0, -1) : Plane) = -(0, 1) by norm_num, map_neg]
  simp only [hDiag, hLeft, intervalIntegral.integral_neg]
  have hLeftFlip : (∫ t in (0 : ℝ)..1, g (0, 1 - t)) = ∫ t in (0 : ℝ)..1, g (0, t) := by
    simpa only [sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
        (fun t ↦ g (0, t)) 1)
  rw [hLeftFlip, sub_eq_add_neg]

/-- The affine parametrization of the triangle with ordered vertices
`a`, `a + u`, and `a + v`. -/
@[expose] public def affineTriangleParam (a u v : Plane) (z : Plane) : Plane :=
  a + (z.1 • u + z.2 • v)

/-- Stokes for an ordered affine triangle in pullback coordinates. Evaluating
the two-form on `u,v` supplies the signed coordinate Jacobian. -/
public theorem integral_extDeriv_plane_oneForm_affineTriangle
    (w : Plane → Plane →L[ℝ] ℝ) (hw : ContDiff ℝ 1 w) (a u v : Plane) :
    (∫ z in standardCoordinateTriangle,
      extDeriv (fun z ↦ asForm (w z)) (affineTriangleParam a u v z) ![u, v]) =
      (∫ t in (0 : ℝ)..1, w (a + t • u) u) +
      (∫ t in (0 : ℝ)..1, w (a + ((1 - t) • u + t • v)) (v - u)) +
      (∫ t in (0 : ℝ)..1, w (a + (1 - t) • v) (-v)) := by
  let L : Plane →L[ℝ] Plane := ((ContinuousLinearMap.id ℝ ℝ).smulRight u).coprod
    ((ContinuousLinearMap.id ℝ ℝ).smulRight v)
  let p := affineTriangleParam a u v
  let w' : Plane → Plane →L[ℝ] ℝ := fun z ↦ (w (p z)).comp L
  have hL (z : Plane) : L z = z.1 • u + z.2 • v := rfl
  have hP (z : Plane) : p z = a + L z := rfl
  have hp : ContDiff ℝ 2 p := by
    change ContDiff ℝ 2 (fun z ↦ a + L z)
    exact contDiff_const.add L.contDiff
  have hDp (z : Plane) : fderiv ℝ p z = L := by
    change fderiv ℝ (fun z ↦ a + L z) z = L
    rw [fderiv_const_add, L.fderiv]
  have hw' : ContDiff ℝ 1 w' := (hw.comp (hp.of_le (by norm_num))).clm_comp contDiff_const
  let form (z : Plane) := asForm (w z)
  have hPull : (fun z ↦ asForm (w' z)) = fun z ↦ (form (p z)).compContinuousLinearMap (fderiv ℝ p z) := by
    funext z
    rw [hDp]
    rfl
  have hBasis : (L : Plane → Plane) ∘ (![(1, 0), (0, 1)] : Fin 2 → Plane) = ![u, v] := by
    funext i
    fin_cases i <;> simp [hL]
  have hPoint (z : Plane) : extDeriv (fun z ↦ asForm (w' z)) z ![(1, 0), (0, 1)] =
      extDeriv form (p z) ![u, v] := by
    have hω : DifferentiableAt ℝ form (p z) := by
      let I : (Plane →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (Plane [⋀^Fin 1]→L[ℝ] ℝ) := asForm
      exact I.toContinuousLinearEquiv.differentiableAt.comp _ (hw.differentiable (by simp) _)
    rw [hPull, extDeriv_pullback hω hp.contDiffAt (by simp), hDp,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, hBasis]
  have hInterior := setIntegral_congr_fun (μ := volume)
    isCompact_standardCoordinateTriangle.isClosed.measurableSet
    (fun z _ ↦ hPoint z)
  change (∫ z in standardCoordinateTriangle, extDeriv form (p z) ![u, v]) = _
  rw [← hInterior, integral_extDeriv_plane_oneForm_standardCoordinateTriangle w' hw']
  have hu : L (1, 0) = u := by simp [hL]
  have hvu : L (-1, 1) = v - u := by simp [hL, sub_eq_add_neg, add_comm]
  have hv : L (0, -1) = -v := by simp [hL]
  simp only [w', ContinuousLinearMap.comp_apply, hu, hvu, hv, hP, hL, zero_smul, add_zero, zero_add]

end LeanGeometry.Ilmanen1995
