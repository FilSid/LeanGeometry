module

public import LeanGeometry.Ilmanen1995.OrientedArea
public import LeanGeometry.Ilmanen1995.TriangleStokes
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Stokes and the curvature integral on a curved coordinate triangle -/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology
open LeanGeometry.Huisken1990 (surfaceDensity)

local notation "Plane" => ℝ × ℝ
local notation "coords" => (![(1, 0), (0, 1)] : Fin 2 → Plane)
local notation "asForm" => ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)

/-- Pulling back a plane one-form along a (C^2) parametrization gives Stokes
on the standard triangle. The boundary terms use the derivatives of the
three actual parametrized arcs in positive boundary order. -/
public theorem integral_extDeriv_plane_oneForm_curvedTriangle
    (w : Plane → Plane →L[ℝ] ℝ) (hw : ContDiff ℝ 1 w) (p : Plane → Plane)
    (hp : ContDiff ℝ 2 p) :
    let γ₀ (t : ℝ) := p (t, 0)
    let γ₁ (t : ℝ) := p (1 - t, t)
    let γ₂ (t : ℝ) := p (0, 1 - t)
    (∫ z in standardCoordinateTriangle,
      extDeriv (fun y ↦ asForm (w y)) (p z) (fun i ↦ fderiv ℝ p z (coords i))) =
      (∫ t in (0 : ℝ)..1, w (γ₀ t) (deriv γ₀ t)) +
      (∫ t in (0 : ℝ)..1, w (γ₁ t) (deriv γ₁ t)) +
      (∫ t in (0 : ℝ)..1, w (γ₂ t) (deriv γ₂ t)) := by
  intro γ₀ γ₁ γ₂
  let w' (z : Plane) : Plane →L[ℝ] ℝ := (w (p z)).comp (fderiv ℝ p z)
  have hw' : ContDiff ℝ 1 w' :=
    (hw.comp (hp.of_le (by norm_num))).clm_comp (hp.fderiv_right (by norm_num))
  let form (z : Plane) := asForm (w z)
  have hPull : (fun z ↦ asForm (w' z)) =
      fun z ↦ (form (p z)).compContinuousLinearMap (fderiv ℝ p z) := rfl
  have hPoint (z : Plane) : extDeriv (fun z ↦ asForm (w' z)) z coords =
      extDeriv form (p z) (fun i ↦ fderiv ℝ p z (coords i)) := by
    have hω : DifferentiableAt ℝ form (p z) :=
      let I : (Plane →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (Plane [⋀^Fin 1]→L[ℝ] ℝ) := asForm
      I.toContinuousLinearEquiv.differentiableAt.comp _ (hw.differentiable (by simp) _)
    rw [hPull, extDeriv_pullback hω hp.contDiffAt (by simp)]
    rfl
  have hInterior := setIntegral_congr_fun (μ := volume)
    isCompact_standardCoordinateTriangle.isClosed.measurableSet (fun z _ ↦ hPoint z)
  change (∫ z in standardCoordinateTriangle, extDeriv form (p z) (fun i ↦ fderiv ℝ p z (coords i))) = _
  rw [← hInterior, integral_extDeriv_plane_oneForm_standardCoordinateTriangle w' hw']
  have hD (z : Plane) : HasFDerivAt p (fderiv ℝ p z) z :=
    (hp.differentiable (by simp) z).hasFDerivAt
  have hP₀ (t : ℝ) : deriv γ₀ t = fderiv ℝ p (t, 0) (1, 0) :=
    ((hD (t, 0)).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t 0))).deriv
  have hSub (t : ℝ) : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
    (hasDerivAt_id t).const_sub 1
  have hP₁ (t : ℝ) : deriv γ₁ t = fderiv ℝ p (1 - t, t) (-1, 1) := by
    have hDiag : HasDerivAt (fun s : ℝ ↦ (1 - s, s)) (-1, 1) t :=
      (hSub t).prodMk (hasDerivAt_id t)
    exact ((hD (1 - t, t)).comp_hasDerivAt (f := fun s : ℝ ↦ (1 - s, s)) t hDiag).deriv
  have hP₂ (t : ℝ) : deriv γ₂ t = fderiv ℝ p (0, 1 - t) (0, -1) := by
    have hLeft : HasDerivAt (fun s : ℝ ↦ ((0, 1 - s) : Plane)) (0, -1) t :=
      (hasDerivAt_const t 0).prodMk (hSub t)
    exact ((hD (0, 1 - t)).comp_hasDerivAt (f := fun s : ℝ ↦ (0, 1 - s)) t hLeft).deriv
  simp only [hP₀, hP₁, hP₂, w', ContinuousLinearMap.comp_apply, γ₀, γ₁, γ₂]

/-- The intrinsic curvature integral on an injectively parametrized curved
image triangle equals the negative connection integral along its three
boundary arcs. The area on the image is the actual induced chart density. -/
public theorem integral_curvature_mul_surfaceDensity_eq_curvedTriangle_image_connection
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Plane → E} (hF : ContDiff ℝ 3 F)
    (b : Plane → Module.Basis (Fin 2) ℝ Plane) (P : Fin 2 → Plane → Plane)
    (hP : ∀ i, ContDiff ℝ 2 (P i))
    (p : Plane → Plane) (hp : ContDiff ℝ 2 p) (hpInj : InjOn p standardCoordinateTriangle)
    (hPx : ∀ x ∈ p '' standardCoordinateTriangle, ∀ i, P i x = b x i)
    (hFrame : ∀ x ∈ p '' standardCoordinateTriangle,
      ∀ᶠ y in 𝓝 x, Orthonormal ℝ (fun i ↦ fderiv ℝ F y (P i y)))
    (hOrient : ∀ z ∈ standardCoordinateTriangle,
      0 ≤ (b (p z)).det (fun i ↦ fderiv ℝ p z (coords i))) :
    let U (z : Plane) := fderiv ℝ F z (P 0 z)
    let V (z : Plane) := fderiv ℝ F z (P 1 z)
    let ωUV := chartConnectionForm U V
    let γ₀ (t : ℝ) := p (t, 0)
    let γ₁ (t : ℝ) := p (1 - t, t)
    let γ₂ (t : ℝ) := p (0, 1 - t)
    (∫ z in p '' standardCoordinateTriangle,
      chartCurvatureNumerator (inducedChartMetric F) z (b z) * surfaceDensity F coords z) =
      -((∫ t in (0 : ℝ)..1, ωUV (γ₀ t) ![deriv γ₀ t]) +
        (∫ t in (0 : ℝ)..1, ωUV (γ₁ t) ![deriv γ₁ t]) +
        (∫ t in (0 : ℝ)..1, ωUV (γ₂ t) ![deriv γ₂ t])) := by
  intro U V ωUV γ₀ γ₁ γ₂
  let w (z : Plane) : Plane →L[ℝ] ℝ := (innerSL ℝ (V z)).comp (fderiv ℝ U z)
  let K (z : Plane) := chartCurvatureNumerator (inducedChartMetric F) z (b z)
  have hD : ContDiff ℝ 2 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hU : ContDiff ℝ 2 U := hD.clm_apply (hP 0)
  have hV : ContDiff ℝ 2 V := hD.clm_apply (hP 1)
  have hW : ContDiff ℝ 1 w :=
    ((innerSL ℝ).contDiff.comp (hV.of_le (by norm_num))).clm_comp (hU.fderiv_right (by norm_num))
  have hStokes := integral_extDeriv_plane_oneForm_curvedTriangle w hW p hp
  have hForm : (fun z ↦ asForm (w z)) = ωUV := rfl
  rw [hForm] at hStokes
  have hpD (z : Plane) : DifferentiableAt ℝ p z := hp.differentiable (by simp) z
  have hCoords : ⇑(Module.Basis.finTwoProd ℝ) = coords := by
    funext j
    fin_cases j <;> simp
  have hDensity (z : Plane) : surfaceDensity F (fun i ↦ fderiv ℝ p z (coords i)) (p z) =
      |(fderiv ℝ p z).toLinearMap.det| * surfaceDensity F coords (p z) := by
    have hFz := hF.differentiable (by norm_num) (p z)
    have hd := LeanGeometry.Huisken1990.surfaceDensity_comp_basis
      (Module.Basis.finTwoProd ℝ) (hpD z) hFz
    rw [hCoords] at hd
    have hc : surfaceDensity (F ∘ p) coords z =
        surfaceDensity F (fun i ↦ fderiv ℝ p z (coords i)) (p z) := by
      unfold surfaceDensity
      rw [fderiv_comp z hFz (hpD z)]
      rfl
    exact hc.symm.trans hd
  have hTri := isCompact_standardCoordinateTriangle.isClosed.measurableSet
  have : (volume : Measure Plane).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  change (∫ z in p '' standardCoordinateTriangle, K z * surfaceDensity F coords z) = _
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hTri
    (fun z _ ↦ (hpD z).hasFDerivAt.hasFDerivWithinAt) hpInj]
  have hArea :
      (∫ z in standardCoordinateTriangle,
        -(|(fderiv ℝ p z).toLinearMap.det| • (K (p z) * surfaceDensity F coords (p z)))) =
      ∫ z in standardCoordinateTriangle, extDeriv ωUV (p z) (fun i ↦ fderiv ℝ p z (coords i)) := by
    refine setIntegral_congr_fun hTri fun z hz ↦ ?_
    have hpz : p z ∈ p '' standardCoordinateTriangle := ⟨z, hz, rfl⟩
    have hPoint := extDeriv_chartConnectionForm_eq_neg_curvature_mul_surfaceDensity
      hF.contDiffAt (b (p z)) P (fun i ↦ (hP i).contDiffAt) (hPx (p z) hpz)
      (hFrame (p z) hpz) (fun i ↦ fderiv ℝ p z (coords i)) (hOrient z hz)
    change _ = extDeriv ωUV (p z) (fun i ↦ fderiv ℝ p z (coords i))
    rw [hPoint, hDensity, smul_eq_mul]
    change _ = - K (p z) * _
    ring
  rw [integral_neg, hStokes] at hArea
  exact neg_eq_iff_eq_neg.mp hArea

end LeanGeometry.Ilmanen1995
