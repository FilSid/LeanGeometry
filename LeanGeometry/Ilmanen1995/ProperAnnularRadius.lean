module

public import LeanGeometry.Ilmanen1995.ProperAnnularCurvature
import LeanGeometry.Ilmanen1995.CurvatureSliceZoomTransport
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The annular material estimate at any positive radius -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open MeasureTheory Set
open scoped ContDiff ENNReal Manifold

universe u

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

/-- Scale the full-coefficient estimate back to the two physical open
balls. Both curvature energies are unchanged on the material preimages.
Only the area error acquires the inverse square of the radius. -/
public theorem annular_curvatureEstimate_radius
    {M : Type u} {E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : ProperImmersedSurfaceSlice M E) (y : E) {n : ℕ∞ω} (hn : n ≠ 0)
    [IsManifold IP n M]
    (hSmooth : ∀ j, ContDiffOn ℝ 3 (S.position ∘ S.inverse j) (S.charts j).target)
    (hImmersionSmooth : ContMDiff IP 𝓘(ℝ, E) n S.position)
    {G : ℕ} (hG : materialTwiceCappedGenus n (univ : Set M) ≤ (G : ℕ∞))
    {r : ℝ} (hr : 0 < r) :
    (∫ x in S.position ⁻¹' Metric.ball y r, S.secondFundamentalSq x ∂S.area) ≤
      (∫ x in S.position ⁻¹' Metric.ball y (2*r), ‖S.meanCurvature x‖ ^ 2 ∂S.area) +
        4 * Real.pi * (G : ℝ) + 24 * r⁻¹ ^ 2 * S.area.real (S.position ⁻¹' Metric.ball y (2*r)) := by
  let T := S.parabolicZoom y hr
  have hSmoothT (j : ℕ) : ContDiffOn ℝ 3 (T.position ∘ T.inverse j) (T.charts j).target :=
    ((hSmooth j).sub contDiffOn_const).const_smul _
  have hSq : ContDiff ℝ n (fun z : E ↦ ‖r⁻¹ • (z-y) - (0 : E)‖ ^ 2) :=
    (((contDiff_id.sub contDiff_const).const_smul _).sub contDiff_const).norm_sq ℝ
  have hρ : ContMDiff IP IR n (fun x ↦ ‖T.position x - 0‖ ^ 2) :=
    hSq.contMDiff.comp hImmersionSmooth
  have h := T.annular_curvatureEstimate 0 hn hSmoothT hρ hG
  have hBall (R : ℝ) : T.position ⁻¹' Metric.ball 0 R = S.position ⁻¹' Metric.ball y (R*r) := by
    ext x
    change dist (r⁻¹ • (S.position x-y)) 0 < R ↔ dist (S.position x) y < R*r
    rw [dist_zero_right,dist_eq_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      inv_mul_lt_iff₀ hr,mul_comm R]
  have hArea : T.area = ENNReal.ofReal (r⁻¹ ^ 2) • S.area := rfl
  have hEnergy (R : ℝ) (f g : M → ℝ) (hfg : ∀ x, f x = r ^ 2 * g x) :
      (∫ x in T.position ⁻¹' Metric.ball 0 R, f x ∂T.area) =
        (∫ x in S.position ⁻¹' Metric.ball y (R*r), g x ∂S.area) := by
    rw [hBall, hArea, show f = fun x ↦ r ^ 2 * g x from funext hfg, Measure.restrict_smul,
      integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, integral_const_mul,
      ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr.ne'), one_mul]
  have hA := hEnergy 1 T.secondFundamentalSq S.secondFundamentalSq
    (S.secondFundamentalSq_parabolicZoom y hr)
  have hH := hEnergy 2 (fun x ↦ ‖T.meanCurvature x‖ ^ 2) (fun x ↦ ‖S.meanCurvature x‖ ^ 2)
    (fun x ↦ by rw [show T.meanCurvature x = r • S.meanCurvature x from
      S.meanCurvature_parabolicZoom y hr x, norm_smul, Real.norm_of_nonneg hr.le, mul_pow])
  have hMass : T.area.real (T.position ⁻¹' Metric.ball 0 2) =
      r⁻¹ ^ 2 * S.area.real (S.position ⁻¹' Metric.ball y (2*r)) := by
    rw [hBall, hArea, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sq_nonneg _)]
    rfl
  rw [hA, one_mul, hH, hMass, ← mul_assoc (24 : ℝ)] at h
  exact h

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
