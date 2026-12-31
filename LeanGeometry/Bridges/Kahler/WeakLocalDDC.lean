module

public import LeanGeometry.Geometry.Kahler.VolumeRicci
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Weak complex Hessian in holomorphic directions

For divergence-free holomorphic fields and their rotations, integration by
parts transfers the complex Hessian on a chart. The fields may have zeros.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory KAWA Complex
open scoped ContDiff

variable {m : ℕ}
local notation "V" => (Fin m → ℂ)
variable {f φ : (Fin m → ℂ) → ℝ} {A B : (Fin m → ℂ) → (Fin m → ℂ)}

private noncomputable def along (A : V → V) (f : V → ℝ) (z : V) : ℝ :=
  fderiv ℝ f z (A z)

private theorem integral_mul_along {g : V → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (hg : ContDiff ℝ 1 g) (hA : Continuous A)
    (hd : ∀ g : V → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      (∫ z, fderiv ℝ g z (A z)) = 0) :
    Integrable (fun z ↦ f z * along A g z) ∧
    (∫ z, f z * along A g z) = -(∫ z, g z * along A f z) := by
  have hAg := (hg.continuous_fderiv one_ne_zero).clm_apply hA
  have hAf := (hf.continuous_fderiv one_ne_zero).clm_apply hA
  have hi : Integrable (fun z ↦ f z * along A g z) :=
    (hf.continuous.mul hAg).integrable_of_hasCompactSupport hfc.mul_right
  have hj : Integrable (fun z ↦ g z * along A f z) := by
    apply (hg.continuous.mul hAf).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro hfc.isCompact
    intro z hz
    simp [fderiv_of_notMem_tsupport ℝ hz]
  have h := hd (f * g) (hf.mul hg) hfc.mul_right
  have hprod (z : V) : fderiv ℝ (f * g) z (A z) = f z * along A g z + g z * along A f z := by
    rw [fderiv_mul (hf.differentiable one_ne_zero z) (hg.differentiable one_ne_zero z)]
    rfl
  simp only [hprod, integral_add hi hj] at h
  exact ⟨hi, eq_neg_of_add_eq_zero_left h⟩

/-- Complex linearity of the derivative of the second field cancels the
two first-order terms that arise from differentiating that field. -/
private theorem localDDC_eq_along (hφ : ContDiff ℝ 2 φ) (hB : ContDiff ℂ 1 B) (z : V) :
    localDDC φ z ![A z,B z] =
      (along (I • A) (along B φ) z - along A (along (I • B) φ) z) / 2 := by
  have hφ' : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have h := hφ'.differentiable one_ne_zero z
  have hB' := (hB.restrict_scalars ℝ).differentiable one_ne_zero z
  have hIB : DifferentiableAt ℝ (I • B) z :=
    ((hB.const_smul I).restrict_scalars ℝ).differentiable one_ne_zero z
  rw [localDDC, extDeriv_dC_eq hφ.contDiffAt]
  unfold along
  rw [fderiv_clm_apply h hB', fderiv_clm_apply h hIB, fderiv_const_smul hB' I,
    (hB.differentiable one_ne_zero z).fderiv_restrictScalars ℝ]
  simp only [leviValue, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, smul_apply, Pi.smul_apply,
    ContinuousLinearMap.coe_restrictScalars', map_smul]
  ring

private theorem integral_mul_localDDC_along (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hφ : ContDiff ℝ 2 φ) (hA : Continuous A) (hB : ContDiff ℂ 1 B)
    (hdivA : ∀ g : V → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      (∫ z, fderiv ℝ g z (A z)) = 0)
    (hdivIA : ∀ g : V → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      (∫ z, fderiv ℝ g z (I • A z)) = 0) :
    Integrable (fun z ↦ f z * localDDC φ z ![A z,B z]) ∧
    (∫ z, f z * localDDC φ z ![A z,B z]) =
      ((∫ z, along (I • B) φ z * along A f z) - (∫ z, along B φ z * along (I • A) f z)) / 2 := by
  have hφ' : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hf' : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have h₁ : ContDiff ℝ 1 (along B φ) := hφ'.clm_apply (hB.restrict_scalars ℝ)
  have h₂ : ContDiff ℝ 1 (along (I • B) φ) :=
    hφ'.clm_apply ((hB.const_smul I).restrict_scalars ℝ)
  obtain ⟨hi, he⟩ := integral_mul_along (A := I • A) hf' hfc h₁ (hA.const_smul I) hdivIA
  obtain ⟨hj, he'⟩ := integral_mul_along hf' hfc h₂ hA hdivA
  simp only [localDDC_eq_along (A := A) hφ hB, ← mul_div_assoc, mul_sub, integral_div]
  refine ⟨(hi.sub hj).div_const 2, ?_⟩
  rw [integral_sub hi hj, he, he', neg_sub_neg]

/-- Test the complex Hessian on an open set in two holomorphic directions.
Each field and its rotation by `I` must have zero distributional divergence.
No regularity of the potential outside the open set is required. -/
theorem integral_mul_localDDC_of_contDiffOn_of_divergenceFree {U : Set V} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ U) {A B : V → V} (hA : ContDiff ℂ 1 A) (hB : ContDiff ℂ 1 B)
    (hdivA : ∀ g : V → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      (∫ z, fderiv ℝ g z (A z)) = 0)
    (hdivB : ∀ g : V → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      (∫ z, fderiv ℝ g z (B z)) = 0)
    (hdivIA : ∀ g : V → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      (∫ z, fderiv ℝ g z (I • A z)) = 0)
    (hdivIB : ∀ g : V → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      (∫ z, fderiv ℝ g z (I • B z)) = 0) :
    Integrable (fun z ↦ f z * localDDC φ z ![A z,B z]) ∧
    Integrable (fun z ↦ φ z * localDDC f z ![A z,B z]) ∧
    (∫ z, f z * localDDC φ z ![A z,B z]) = ∫ z, φ z * localDDC f z ![A z,B z] := by
  obtain ⟨F, hF, hFc, hFf⟩ := hc.isCompact.exists_contDiff_eventuallyEq 2
    (fun z hz ↦ hf.contDiffAt (hU.mem_nhds (hs hz)))
  have hleft (z : V) : f z * localDDC φ z ![A z,B z] = F z * localDDC φ z ![A z,B z] := by
    by_cases hz : z ∈ tsupport φ
    · rw [(hFf z hz).eq_of_nhds]
    · have hd : z ∉ tsupport (fderiv ℝ φ) := fun h ↦ hz (tsupport_fderiv_subset ℝ h)
      simp [localDDC, extDeriv_dC_eq hφ.contDiffAt, leviValue, fderiv_of_notMem_tsupport ℝ hd]
  have hright (z : V) : φ z * localDDC f z ![A z,B z] =
      -(φ z * localDDC F z ![B z,A z]) := by
    by_cases hz : z ∈ tsupport φ
    · rw [← localDDC_congr (hFf z hz), ← mul_neg]
      have h := (localDDC F z).toAlternatingMap.map_swap ![B z,A z]
        (show (0 : Fin 2) ≠ 1 by decide)
      rw [show ![B z,A z] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = ![A z,B z] by
        funext i
        fin_cases i <;> rfl] at h
      exact congrArg (φ z * ·) h
    · simp [image_eq_zero_of_notMem_tsupport hz]
  -- Interchange the fields with the potentials, using alternation for the sign.
  obtain ⟨hi, he⟩ := integral_mul_localDDC_along hF hFc hφ hA.continuous hB hdivA hdivIA
  obtain ⟨hj, he'⟩ := integral_mul_localDDC_along hφ hc hF hB.continuous hA hdivB hdivIB
  simp only [hleft, hright, integral_neg]
  refine ⟨hi, hj.neg, ?_⟩
  simp_rw [he, he', mul_comm (along _ F _) _, ← neg_div, neg_sub]

end LeanGeometry.Kahler
