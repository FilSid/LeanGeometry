module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRicci
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.Ring

/-! # Weak Ricci identity on the uniformizing charts of a circle reduction

Test the smooth part of Sun–Zhang (3.4) in constant directions against
Lebesgue measure. The density needs to be smooth only on the chart.
This concerns the cover, without any assertion about the coarse branch current.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory KAWA Complex
open scoped ContDiff Manifold

variable {m : ℕ}
local notation "V" => (Fin m → ℂ)

section Local

variable {f φ : (Fin m → ℂ) → ℝ}

private theorem integrable_mul_hessian (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hφ : ContDiff ℝ 2 φ) (u v : V) :
    Integrable (fun z ↦ f z * fderiv ℝ (fderiv ℝ φ) z u v) := by
  have hp : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have h := ((hp.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y := u))).clm_apply (continuous_const (y := v))
  exact (hf.continuous.mul h).integrable_of_hasCompactSupport hc.mul_right

private theorem integral_mul_hessian_comm (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u v : V) :
    (∫ z, f z * fderiv ℝ (fderiv ℝ φ) z u v) =
      ∫ z, φ z * fderiv ℝ (fderiv ℝ f) z u v := by
  have h₁ := TauCeti.integral_bilinear_fderiv_apply_eq_neg_integral_fderiv_fderiv_apply
    (μ := volume) (ContinuousLinearMap.mul ℝ ℝ) (fun _ _ ↦ hφ.contDiffAt)
    (hf.of_le (by norm_num)) hfc v u
  have h₂ := TauCeti.integral_bilinear_fderiv_apply_eq_neg_integral_fderiv_fderiv_apply
    (μ := volume) (ContinuousLinearMap.mul ℝ ℝ) (fun _ _ ↦ hf.contDiffAt)
    (hφ.of_le (by norm_num)) hc u v
  have hs (z : V) := (hf.contDiffAt (x := z) |>.isSymmSndFDerivAt (by simp)).eq v u
  simp only [ContinuousLinearMap.mul_apply', hs] at h₁ h₂
  simp_rw [mul_comm (f _) _, mul_comm (φ _) _]
  apply neg_injective
  rw [← h₁, ← h₂]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ mul_comm _ _)

private theorem localDDC_apply_hessian (hφ : ContDiff ℝ 2 φ) (x u v : V) :
    localDDC φ x ![u,v] =
      (fderiv ℝ (fderiv ℝ φ) x (I • u) v - fderiv ℝ (fderiv ℝ φ) x u (I • v)) / 2 := by
  rw [localDDC, extDeriv_dC_eq hφ.contDiffAt]
  simp only [leviValue]
  ring

/-- The smooth complex Hessian on an open chart represents its distributional
complex Hessian. The integrals over the ambient space do not require any
control of the density outside the chart. -/
theorem integral_mul_localDDC_of_contDiffOn {U : Set V} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ U) (u v : V) :
    Integrable (fun z ↦ f z * localDDC φ z ![u,v]) ∧
    Integrable (fun z ↦ φ z * localDDC f z ![u,v]) ∧
    (∫ z, f z * localDDC φ z ![u,v]) = ∫ z, φ z * localDDC f z ![u,v] := by
  obtain ⟨F, hF, hFc, hFf⟩ := hc.isCompact.exists_contDiff_eventuallyEq 2
    (fun z hz ↦ hf.contDiffAt (hU.mem_nhds (hs hz)))
  have hleft (z : V) : f z * localDDC φ z ![u,v] = F z * localDDC φ z ![u,v] := by
    by_cases hz : z ∈ tsupport φ
    · rw [(hFf z hz).eq_of_nhds]
    · have hd : z ∉ tsupport (fderiv ℝ φ) := fun h ↦ hz (tsupport_fderiv_subset ℝ h)
      simp [localDDC_apply_hessian hφ, fderiv_of_notMem_tsupport ℝ hd]
  have hright (z : V) : φ z * localDDC f z ![u,v] = φ z * localDDC F z ![u,v] := by
    by_cases hz : z ∈ tsupport φ
    · rw [localDDC_congr (hFf z hz)]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  simp only [hleft, hright]
  simp only [localDDC_apply_hessian hφ, localDDC_apply_hessian hF,
    ← mul_div_assoc, mul_sub, integral_div]
  have hi := integrable_mul_hessian hF hFc hφ
  have hj := integrable_mul_hessian hφ hc hF
  refine ⟨((hi _ _).sub (hi _ _)).div_const 2, ((hj _ _).sub (hj _ _)).div_const 2, ?_⟩
  rw [integral_sub (hi _ _) (hi _ _), integral_sub (hj _ _) (hj _ _),
    integral_mul_hessian_comm hF hFc hφ hc, integral_mul_hessian_comm hF hFc hφ hc]

end Local

namespace IsPositiveForm.CircleQuotientChart

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

/-- Testing minus the logarithm of the reduced volume density on the uniformizer
gives the height formula throughout the chart, including over isotropy points. -/
theorem integral_neg_log_det_reducedMatrix_mul_localDDC [T3Space X]
    {f : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hhol : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ω
      (fun b : X ↦ g • b))
    (hf : ∀ (g : Circle) (b : X), f (g • b) = f b)
    (hm : ∀ b, hw.momentOperator f a u b = 0)
    {φ : V → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ (C.U : Set (Fin (m + 1 - 1) → ℂ))) (v r : V) :
    Integrable (fun z ↦ -Real.log (C.reducedMatrix z).det.re * localDDC φ z ![v,r]) ∧
    Integrable (fun z ↦ φ z * (a • C.reducedForm t z -
      (a * t) • ((2 : ℝ) • localDDC (fun b : V ↦ C.y (t,b)) z) +
        localDDC (C.ricciCorrection f) z) ![v,r]) ∧
    (∫ z, -Real.log (C.reducedMatrix z).det.re * localDDC φ z ![v,r]) =
      ∫ z, φ z * (a • C.reducedForm t z -
        (a * t) • ((2 : ℝ) • localDDC (fun b : V ↦ C.y (t,b)) z) +
          localDDC (C.ricciCorrection f) z) ![v,r] := by
  let ρ := fun z ↦ Real.log (C.reducedMatrix z).det.re
  have hρ : ContDiffOn ℝ 2 ρ (C.U : Set (Fin (m + 1 - 1) → ℂ)) := fun _ hz ↦
    ((C.contDiffAt_log_det_reducedMatrix hz).of_le (by simp)).contDiffWithinAt
  obtain ⟨hl, hr, he⟩ := integral_mul_localDDC_of_contDiffOn C.isOpen_U hρ hφ hc hφU v r
  have h (z : V) : φ z * (a • C.reducedForm t z -
      (a * t) • ((2 : ℝ) • localDDC (fun b : V ↦ C.y (t,b)) z) +
        localDDC (C.ricciCorrection f) z) ![v,r] = -(φ z * localDDC ρ z ![v,r]) := by
    by_cases hz : z ∈ tsupport φ
    · rw [← C.reducedRicci_eq_height hs hhol hf hm (hφU hz), reducedRicci,
        ContinuousAlternatingMap.neg_apply, mul_neg]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  simp only [h, neg_mul, integral_neg]
  exact ⟨hl.neg, hr.neg, congrArg Neg.neg he⟩

end IsPositiveForm.CircleQuotientChart
end LeanGeometry.Kahler
