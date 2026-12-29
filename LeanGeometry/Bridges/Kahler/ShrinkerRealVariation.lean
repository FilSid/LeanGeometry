module

public import DifferentialGeometry.Geometry.Comparison.Variation.Curve.ArcLength
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic
import DifferentialGeometry.Geometry.Comparison.BonnetMyers.LengthBound
import DifferentialGeometry.Geometry.Comparison.Variation.PerpendicularFrame.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Index inequality on minimizing geodesics

The second variation along parallel fields normal to a unit-speed geodesic
bounds the weighted Ricci integral for arbitrary smooth scalar weights
vanishing at both endpoints.
-/

public section
namespace LeanGeometry.Kahler

open Bundle Manifold MeasureTheory Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation
open DifferentialGeometry.Geometry.Comparison.Variation.PerpendicularFrame
open DifferentialGeometry.Geometry.Geodesic.Equation
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {γ : ℝ → M} {L : ℝ}

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem index_integrable_of_parallel (g : SmoothRiemannianMetric I M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hL : 0 < L)
    (e : SectionAlongCurve E)
    (hed : ∀ t ∈ Icc 0 L, DifferentiableAt ℝ (chartRepAt (I := I) γ e.toFun t) t)
    (hepar : ∀ t ∈ Icc 0 L, covDerivAlong g γ e.toFun t = 0)
    (he : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ t) (e.toFun t)))
    (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) :
    IntervalIntegrable (fun s ↦ indexFormIntegrand g γ
      (SectionAlongCurve.smulFun w e).toFun (SectionAlongCurve.smulFun w e).toFun s)
      volume 0 L := by
  let V : ∀ s, TangentSpace I (γ s) := (SectionAlongCurve.smulFun w e).toFun
  let U : ∀ t, TangentSpace I (γ t) := fun s ↦ mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)
  have hvel : Continuous (fun t ↦ TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
      (γ t) (U t)) := by
    have h := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_id.prodMk (continuous_const (y := (1 : ℝ))))
    exact (hγ.continuous_tangentMap (by simp)).comp h
  have hV := contMDiff_smul_bundleField_perp (V := e.toFun) hγ
    (contMDiff_iff_contDiff.mpr hw) he
  have hdw : ContDiff ℝ ∞ (deriv w) := (contDiff_infty_iff_deriv.mp hw).2
  have hDV := contMDiff_smul_bundleField_perp (V := e.toFun) hγ
    (contMDiff_iff_contDiff.mpr hdw) he
  have hR := riemannOp_along_curve_continuousOn (s := Icc 0 L) (γ := γ) (v := V)
    (w := U) (z := U) g hγ.continuous.continuousOn hV.continuous.continuousOn
    hvel.continuousOn hvel.continuousOn
  have h₁ := continuousOn_g_inner_along_curve (s := Icc 0 L) (γ := γ) g
    hDV.continuous.continuousOn hDV.continuous.continuousOn
  have h₂ := continuousOn_g_inner_along_curve g hR hV.continuous.continuousOn
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hL.le]
  refine (h₁.sub h₂).congr fun s hs ↦ ?_
  have h : covDerivAlong g γ (SectionAlongCurve.smulFun w e).toFun s =
      deriv w s • e.toFun s := by
    have hs' := ParallelTransport.Derivative.covDerivAlong_smulFun g γ w e.toFun s
      (hw.differentiable (by simp) s) (hed s hs)
    rwa [hepar s hs, smul_zero, add_zero] at hs'
  simp only [indexFormIntegrand, h]
  rfl

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
/-- An arbitrary smooth endpoint-vanishing test weight gives a nonnegative
sum of transverse second variations. -/
theorem index_integral_nonneg_of_minimizing [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hL : 0 < L)
    (hgeo : IsGeodesicOn g γ (Icc 0 L))
    (hmin : ∀ η : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc 0 L) →
      η 0 = γ 0 → η L = γ L → Curve.arcLength g γ 0 L ≤ Curve.arcLength g η 0 L)
    (hunit : ∀ t ∈ Icc 0 L,
      g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = 1)
    (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) (h₀ : w 0 = 0) (h₁ : w L = 0) :
    0 ≤ ∫ t in (0 : ℝ)..L, (Module.finrank ℝ E - 1 : ℝ) * (deriv w t) ^ 2 -
      w t ^ 2 * ricciTensor g (γ t)
        (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) := by
  obtain ⟨e, hd, hp, hon, hperp, he⟩ :=
    exists_parallel_perp_frame g γ hγ hL hgeo (hunit 0 (left_mem_Icc.mpr hL.le))
  have hsum := Comparison.BonnetMyers.sum_index_form_weighted_frame_eq_integral
    g (γ := γ) hL (fun t ↦ mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) (fun _ _ ↦ rfl) hunit e hd hp hon hperp
    (w := w) (hw.contDiffOn.of_le (by simp)) (fun i ↦
      index_integrable_of_parallel g hγ hL (e i) (hd i) (hp i) (he i) w hw)
  rw [← hsum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hV := contMDiff_smul_bundleField_perp (V := (e i).toFun) hγ
    (contMDiff_iff_contDiff.mpr hw) (he i)
  refine indexForm_nonneg_of_minimising_geodesic g γ L
    (SectionAlongCurve.smulFun w (e i)).toFun hL.le
    (hV.of_le (by norm_num)) hgeo hmin hunit ?_ ?_ ?_
  · intro t ht
    let B : E →L[ℝ] E →L[ℝ] ℝ := g.inner (γ t)
    let v : E := mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)
    have h : B ((e i).toFun t) v = 0 := hperp t ht i
    change B (w t • (e i).toFun t) v = 0
    rw [map_smul, smul_apply, h, smul_zero]
  · simp only [SectionAlongCurve.smulFun_toFun, h₀, zero_smul]
  · simp only [SectionAlongCurve.smulFun_toFun, h₁, zero_smul]

end LeanGeometry.Kahler
