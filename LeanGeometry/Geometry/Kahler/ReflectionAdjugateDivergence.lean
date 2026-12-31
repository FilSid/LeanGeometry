module

public import LeanGeometry.Geometry.Kahler.ReflectionAdjugate
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Divergence of the normal power adjugate

The tangential coefficient of each adjugate field depends only on the
normal coordinate. Integration by parts in fixed tangent directions
therefore produces no derivative of the coefficient, even on the branch.
-/

public section
namespace LeanGeometry.ReflectionCoordinates

open Complex MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

private theorem integral_fderiv_tangent {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (L : E →L[ℂ] ℂ) {v : E} (hv : L v = 0)
    {a : ℂ → ℝ} (ha : ContDiff ℝ 1 a) :
    Integrable (fun z ↦ a (L z) * fderiv ℝ g z v) μ ∧
    (∫ z, a (L z) * fderiv ℝ g z v ∂μ) = 0 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hb : ContDiff ℝ 1 (a ∘ L) := ha.comp (L.restrictScalars ℝ).contDiff
  have he (z : E) :
      a (L z) * fderiv ℝ g z v = fderiv ℝ ((a ∘ L) * g) z v := by
    have hz : fderiv ℝ (a ∘ L) z v = 0 := by
      have h := (ha.differentiable one_ne_zero (L z)).hasFDerivAt.comp z
        (L.restrictScalars ℝ).hasFDerivAt
      exact (DFunLike.congr_fun h.fderiv v).trans (by
        change fderiv ℝ a (L z) (L v) = 0
        rw [hv, map_zero])
    rw [fderiv_mul (hb.differentiable one_ne_zero z) (hg.differentiable one_ne_zero z)]
    simp [hz]
  simp only [he]
  exact ⟨TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hb.mul hg) hc.mul_left v,
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hb.mul hg) hc.mul_left v⟩

variable {H : Type*} [Group H] {ρ : ContRepresentation ℂ H E} {D : Submodule ℂ E}
    (B : ReflectionCoordinates ρ D)

local notation "r" => (Nat.card (linearFixingSubgroup ρ D))

/-- Every complex multiple of the adjugate direction has zero weak divergence.
The derivative of a compactly supported real test along it is integrable. -/
theorem integrable_and_integral_fderiv_smul_normalAdjugate_eq_zero (c : ℂ) (u : E) {g : E → ℝ}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    Integrable (fun z ↦ fderiv ℝ g z (c • B.normalAdjugate z u)) μ ∧
    (∫ z, fderiv ℝ g z (c • B.normalAdjugate z u) ∂μ) = 0 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let L := (ContinuousLinearMap.fst ℂ ℂ D).comp B.e.toContinuousLinearMap
  let n := c • B.e.symm ((B.e u).1, 0)
  let v := c • B.e.symm (0, (B.e u).2)
  let J := fun a : ℂ ↦ (r : ℂ) * a ^ (r - 1)
  have hJ : ContDiff ℝ 1 J := contDiff_const.mul (contDiff_id.pow _)
  have hv : L v = 0 := by simp [L, v]
  have hi : L (I • v) = 0 := by rw [map_smul, hv, smul_zero]
  have hsplit (a : ℂ) : a • v = a.re • v + a.im • I • v := by
    have h : a.re • (1 : ℂ) + a.im • I = a := by
      rw [real_smul, real_smul, mul_one, re_add_im]
    exact (congrArg (· • v) h.symm).trans (by rw [add_smul, smul_assoc, smul_assoc, one_smul])
  have he (z : E) : c • B.normalAdjugate z u =
      n + ((J (L z)).re • v + (J (L z)).im • I • v) := by
    rw [← hsplit, normalAdjugate, B.det_fderiv_normalPower]
    unfold n v
    rw [smul_comm (J (L z)) c, ← smul_add, ← map_smul B.e.symm (J (L z)), ← map_add]
    simp [Prod.smul_mk, L, J]
  obtain ⟨hr, er⟩ := integral_fderiv_tangent μ hg hc L hv (reCLM.contDiff.comp hJ)
  obtain ⟨him, eim⟩ := integral_fderiv_tangent μ hg hc L hi (imCLM.contDiff.comp hJ)
  have hn := TauCeti.integrable_fderiv_apply_of_hasCompactSupport (μ := μ) hg hc n
  have en := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := μ) hg hc n
  simp only [Function.comp_apply, reCLM_apply, imCLM_apply] at hr er him eim
  simp only [he, map_add, map_smul, smul_eq_mul]
  refine ⟨hn.add (hr.add him), ?_⟩
  have hri : Integrable (fun z ↦ (J (L z)).re * fderiv ℝ g z v +
      (J (L z)).im * fderiv ℝ g z (I • v)) μ := hr.add him
  rw [integral_add hn hri, integral_add hr him, er, eim, en, add_zero, add_zero]

/-- The adjugate direction is divergence free. -/
theorem integral_fderiv_normalAdjugate_eq_zero (u : E) {g : E → ℝ}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    (∫ z, fderiv ℝ g z (B.normalAdjugate z u) ∂μ) = 0 := by
  simpa only [one_smul] using
    (B.integrable_and_integral_fderiv_smul_normalAdjugate_eq_zero μ 1 u hg hc).2

/-- The complex rotation of the adjugate direction is also divergence free. -/
theorem integral_fderiv_I_smul_normalAdjugate_eq_zero (u : E) {g : E → ℝ}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    (∫ z, fderiv ℝ g z (I • B.normalAdjugate z u) ∂μ) = 0 :=
  (B.integrable_and_integral_fderiv_smul_normalAdjugate_eq_zero μ I u hg hc).2

end LeanGeometry.ReflectionCoordinates
