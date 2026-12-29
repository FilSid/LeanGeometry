module

public import LeanGeometry.Bridges.Kahler.DirectImageIntegral
public import LeanGeometry.Geometry.Kahler.MetricGradient
public import LeanGeometry.Geometry.Kahler.VolumeRicci
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! # The two variations of a normalized fiber density

Write a family near the reference fiber as exp(f) times its value there.
When the total mass is constant, the score ∂f has mean zero, and its
squared norm integrates to minus the average of the complex Hessian,
with the same unnormalized measure on both sides.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Filter Set MeasureTheory
open scoped ContDiff Topology

variable {d : ℕ}
local notation "V" => (Fin d → ℂ)
local notation "Cov" => (V →L[ℝ] ℝ)
local notation "Hess" => (V →L[ℝ] Cov)

/-- Evaluation of the holomorphic part on one vector, real linear in the covector. -/
@[expose] noncomputable def holomorphicPartAt (v : V) : Cov →L[ℝ] ℂ :=
  (2 : ℂ)⁻¹ • (ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ v) -
    I • ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ (I • v)))

@[simp] theorem holomorphicPartAt_apply (v : V) (D : Cov) :
    holomorphicPartAt v D = holomorphicPart D v := by
  apply Complex.ext <;> simp only [holomorphicPartAt, _root_.smul_apply, _root_.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, ofRealCLM_apply,
    smul_eq_mul, inv_mul_eq_div, div_ofNat_re, div_ofNat_im, sub_re, sub_im, ofReal_re,
    ofReal_im, I_mul_re, I_mul_im, holomorphicPart, LinearMap.coe_mk, AddHom.coe_mk] <;> ring

private noncomputable def leviAt (v : V) : Hess →L[ℝ] ℝ :=
  let L (u : V) := (ContinuousLinearMap.apply ℝ ℝ u).comp
    (ContinuousLinearMap.apply ℝ Cov u)
  (4 : ℝ)⁻¹ • (L v + L (I • v))

private theorem leviAt_hessian {g : V → ℝ} {y : V} (hg : ContDiffAt ℝ 2 g y) (v : V) :
    leviAt v (fderiv ℝ (fderiv ℝ g) y) = localDDC g y ![v,I • v] / 2 := by
  rw [localDDC, extDeriv_dC_eq hg]
  simp only [leviAt, _root_.smul_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul, leviValue, smul_smul, I_mul_I, neg_one_smul,
    map_neg]
  ring

private theorem leviAt_exp {g : V → ℝ} {y : V} (hg : ContDiffAt ℝ 2 g y) (hy : g y = 0)
    (v : V) :
    leviAt v (fderiv ℝ (fderiv ℝ (fun t ↦ Real.exp (g t))) y) =
      localDDC g y ![v,I • v] / 2 + ‖holomorphicPart (fderiv ℝ g y) v‖ ^ 2 := by
  have hd := hg.differentiableAt two_ne_zero
  have he : fderiv ℝ (fun t ↦ Real.exp (g t)) =ᶠ[𝓝 y] fun t ↦ Real.exp (g t) • fderiv ℝ g t :=
    (hg.eventually (by simp)).mono fun _ h ↦ fderiv_exp (h.differentiableAt two_ne_zero)
  rw [he.fderiv_eq, fderiv_fun_smul hd.exp
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one), fderiv_exp hd,
    hy, Real.exp_zero, one_smul, one_smul, map_add, leviAt_hessian hg, Complex.sq_norm]
  simp only [leviAt, _root_.smul_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    normSq_apply, holomorphicPart, LinearMap.coe_mk, AddHom.coe_mk]
  ring

namespace IsSmoothFamilyOn

variable {A X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace X]
    [ChartedSpace A X]
    {U : Set (Fin d → ℂ)} {y : Fin d → ℂ} {f : (Fin d → ℂ) → X → ℝ}

/-- The complex Hessian in a fixed base direction varies continuously on the fiber. -/
theorem continuous_localDDC (hf : IsSmoothFamilyOn A f U) (hU : IsOpen U)
    (hy : y ∈ U) (v : V) :
    Continuous (fun x ↦ localDDC (fun t ↦ f t x) y ![v,I • v]) := by
  have h := ((hf.fderiv_left hU).fderiv_left hU).continuous hy
  apply ((leviAt v).continuous.comp h |>.mul (continuous_const (y := (2 : ℝ)))).congr
  intro x
  exact (congrArg (· * 2) (leviAt_hessian ((hf.contDiffAt hy x).of_le (by simp)) v)).trans
    (div_mul_cancel₀ _ two_ne_zero)

variable [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]

/-- First and second variation when the integral of the density is locally constant.
The logarithm vanishes on the reference fiber, so all integrals use its actual measure. -/
theorem variation_of_integral_exp_eq_const (hf : IsSmoothFamilyOn A f U) (hU : IsOpen U)
    (hy : y ∈ U) (hzero : ∀ x, f y x = 0) {c : ℝ}
    (hc : (fun t ↦ ∫ x, Real.exp (f t x) ∂μ) =ᶠ[𝓝 y] fun _ ↦ c) (v : V) :
    let S := fun x ↦ holomorphicPart (fderiv ℝ (fun t ↦ f t x) y) v
    (∫ x, S x ∂μ) = 0 ∧
      (∫ x, ‖S x‖ ^ 2 ∂μ) = ∫ x, -(localDDC (fun t ↦ f t x) y ![v,I • v]) / 2 ∂μ := by
  intro S
  let g := fun t x ↦ Real.exp (f t x)
  have hg : IsSmoothFamilyOn A g U := fun t ht e z hz ↦ (hf t ht e z hz).exp
  let D := fun t x ↦ fderiv ℝ (fun b ↦ g b x) t
  have hd : IsSmoothFamilyOn A D U := hg.fderiv_left hU
  have hD : (fun t ↦ ∫ x, D t x ∂μ) =ᶠ[𝓝 y] fun _ ↦ 0 := by
    filter_upwards [hU.eventually_mem hy, hc.eventuallyEq_nhds] with t ht he
    exact ((hg.hasFDerivAt_integral μ hU ht).fderiv.symm.trans he.fderiv_eq).trans
      (fderiv_const_apply _)
  have hS : S = fun x ↦ holomorphicPartAt v (D y x) := by
    funext x
    dsimp only [S, D, g]
    rw [fderiv_exp ((hf.contDiffAt hy x).differentiableAt (by simp)), hzero,
      Real.exp_zero, one_smul, holomorphicPartAt_apply]
  constructor
  · rw [hS, (holomorphicPartAt v).integral_comp_comm
      ((hd.continuous hy).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      hD.eq_of_nhds, map_zero]
  let H := fun x ↦ fderiv ℝ (fun b ↦ D b x) y
  have hH : (∫ x, H x ∂μ) = 0 :=
    ((hd.hasFDerivAt_integral μ hU hy).fderiv.symm.trans hD.fderiv_eq).trans
      (fderiv_const_apply _)
  have hHi := ((hd.fderiv_left hU).continuous hy).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hSi : Integrable (fun x ↦ ‖S x‖ ^ 2) μ := by
    rw [hS]
    exact (((holomorphicPartAt v).continuous.comp (hd.continuous hy)).norm.pow 2)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (x : X) : -(localDDC (fun t ↦ f t x) y ![v,I • v]) / 2 =
      ‖S x‖ ^ 2 - leviAt v (H x) := by
    dsimp only [S, H, D, g]
    rw [leviAt_exp ((hf.contDiffAt hy x).of_le (by simp)) (hzero x)]
    ring
  simp_rw [he]
  rw [integral_sub hSi ((leviAt v).integrable_comp hHi),
    (leviAt v).integral_comp_comm hHi, hH, map_zero, sub_zero]

end IsSmoothFamilyOn
end LeanGeometry.Kahler
