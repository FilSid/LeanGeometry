module

public import LeanGeometry.Bridges.Kahler.PoincareLelongCoordinate
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Poincaré–Lelong for linear hyperplanes

In the covering chart of Sun–Zhang (3.3)–(3.4), take the defining equation
of a hyperplane as the first coordinate of a complex linear automorphism.
The measure along the hyperplane uses the remaining coordinates. The
absolute inverse real determinant transports ambient Lebesgue measure.
-/

public section

namespace LeanGeometry.Kahler

open MeasureTheory KAWA Complex Set
open scoped ContDiff

variable {m : ℕ} {φ : (Fin (m + 1) → ℂ) → ℝ}
local notation "V" => (Fin m → ℂ)
local notation "W" => (Fin (m + 1) → ℂ)

variable (e : (Fin (m + 1) → ℂ) ≃L[ℂ] (Fin (m + 1) → ℂ))

/-- The logarithmic potential is locally integrable across the whole hyperplane. -/
theorem locallyIntegrable_log_normSq_linearCoord :
    LocallyIntegrable (fun z : W ↦ Real.log (normSq (e z 0))) := by
  have h := locallyIntegrableOn_univ.mpr (locallyIntegrable_log_normSq_firstCoord m)
  exact locallyIntegrableOn_univ.mp
    (h.comp_continuousLinearEquiv_of_mapsTo (e.restrictScalars ℝ) (mapsTo_univ _ _))

/-- Absolute integrability of each tested coefficient of the weak complex Hessian. -/
theorem integrable_log_normSq_linearCoord_mul_localDDC
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u v : W) :
    Integrable (fun z : W ↦ Real.log (normSq (e z 0)) * localDDC φ z ![u,v]) :=
  integrable_mul_localDDC (locallyIntegrable_log_normSq_linearCoord e) hφ hc u v

/-- Integrability of the test restricted to a fiber of the linear coordinate. -/
theorem integrable_linearCoord_slice (hφ : Continuous φ) (hc : HasCompactSupport φ) (a : ℂ) :
    Integrable (fun y : V ↦ φ (e.symm (Fin.cons a y))) :=
  integrable_firstCoord_slice (hφ.comp e.symm.continuous)
    (hc.comp_isClosedEmbedding e.symm.toHomeomorph.isClosedEmbedding) a

private theorem localDDC_comp_symm (hφ : ContDiff ℝ 2 φ) (z u v : W) :
    localDDC (φ ∘ e.symm) (e z) ![e u, e v] = localDDC φ z ![u,v] := by
  unfold localDDC
  rw [extDeriv_dC_comp_complex hφ.contDiffAt e.symm.contDiff.contDiffAt, e.symm.fderiv]
  simp

/-- Poincaré–Lelong in arbitrary complex linear coordinates. The oriented
normal area is evaluated on the two transformed directions. -/
theorem integral_log_normSq_linearCoord_mul_localDDC
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u v : W) :
    (∫ z : W, Real.log (normSq (e z 0)) * localDDC φ z ![u,v]) =
      |(LinearMap.det (e.restrictScalars ℝ : W →ₗ[ℝ] W))⁻¹| *
        ((star (e u 0) * e v 0).im *
          (2 * Real.pi * ∫ y : V, φ (e.symm (Fin.cons (0 : ℂ) y)))) := by
  have hψ : ContDiff ℝ 2 (φ ∘ e.symm) := hφ.comp (e.symm.restrictScalars ℝ).contDiff
  have hψc := hc.comp_isClosedEmbedding e.symm.toHomeomorph.isClosedEmbedding
  have hmap : volume.map e =
      ENNReal.ofReal |(LinearMap.det (e.restrictScalars ℝ : W →ₗ[ℝ] W))⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume
      (LinearEquiv.isUnit_det' (e.restrictScalars ℝ).toLinearEquiv).ne_zero
  have hcov := integral_map_equiv (μ := volume) e.toHomeomorph.toMeasurableEquiv
    (fun z : W ↦ Real.log (normSq (z 0)) * localDDC (φ ∘ e.symm) z ![e u, e v])
  simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph,
    localDDC_comp_symm e hφ] at hcov
  rw [← hcov, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
    smul_eq_mul, integral_log_normSq_firstCoord_mul_localDDC hψ hψc]
  rfl

private theorem integral_localDDC_eq_zero (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (u v : W) : (∫ z : W, localDDC φ z ![u,v]) = 0 := by
  have hd : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hi (a : W) := TauCeti.integrable_fderiv_apply_of_hasCompactSupport
    (μ := volume) hd (hc.fderiv ℝ) a
  have hij (a b : W) : Integrable (fun z ↦ fderiv ℝ (fderiv ℝ φ) z a b) :=
    (ContinuousLinearMap.apply ℝ ℝ b).integrable_comp (hi a)
  have hz (a b : W) : (∫ z, fderiv ℝ (fderiv ℝ φ) z a b) = 0 := by
    rw [← ContinuousLinearMap.integral_apply (hi a),
      TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hd (hc.fderiv ℝ)]
    rfl
  simp only [localDDC, extDeriv_dC_eq hφ.contDiffAt, leviValue]
  rw [integral_const_mul, integral_div, integral_sub (hij _ _) (hij _ _), hz, hz,
    sub_self, zero_div, mul_zero]

private theorem ae_linearCoord_ne_zero : ∀ᵐ z : W, e z 0 ≠ 0 := by
  let f : W →ₗ[ℝ] ℂ :=
    (LinearMap.proj 0 : W →ₗ[ℝ] ℂ).comp (e.restrictScalars ℝ : W →ₗ[ℝ] W)
  have hf : LinearMap.ker f ≠ ⊤ := by
    intro h
    have hz : e.symm 1 ∈ LinearMap.ker f := h.symm ▸ Submodule.mem_top
    change e (e.symm 1) 0 = 0 at hz
    simp at hz
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact Measure.addHaar_submodule volume (LinearMap.ker f) hf

/-- Multiplying a defining equation by a nonzero constant adds a constant
to its potential almost everywhere. The weak complex Hessian is unchanged. -/
theorem integral_log_normSq_mul_linearCoord_mul_localDDC {c : ℂ} (hc₀ : c ≠ 0)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u v : W) :
    (∫ z : W, Real.log (normSq (c * e z 0)) * localDDC φ z ![u,v]) =
      ∫ z : W, Real.log (normSq (e z 0)) * localDDC φ z ![u,v] := by
  have hi := integrable_mul_localDDC (locallyIntegrable_const (Real.log (normSq c))) hφ hc u v
  have hj := integrable_log_normSq_linearCoord_mul_localDDC e hφ hc u v
  calc
    _ = ∫ z : W, Real.log (normSq c) * localDDC φ z ![u,v] +
          Real.log (normSq (e z 0)) * localDDC φ z ![u,v] := by
      refine integral_congr_ae ?_
      filter_upwards [ae_linearCoord_ne_zero e] with z hz
      rw [map_mul, Real.log_mul (normSq_pos.mpr hc₀).ne' (normSq_pos.mpr hz).ne', add_mul]
    _ = _ := by
      rw [integral_add hi hj, integral_const_mul, integral_localDDC_eq_zero hφ hc, mul_zero,
        zero_add]

/-- Two systems of complex linear coordinates defining the same hyperplane
give identical weak pairings, regardless of the tangential coordinates. -/
theorem integral_log_normSq_linearCoord_mul_localDDC_congr (f : W ≃L[ℂ] W)
    (hker : ∀ z : W, e z 0 = 0 ↔ f z 0 = 0)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u v : W) :
    (∫ z : W, Real.log (normSq (e z 0)) * localDDC φ z ![u,v]) =
      ∫ z : W, Real.log (normSq (f z 0)) * localDDC φ z ![u,v] := by
  let w := f.symm 1
  have hw : f w 0 = 1 := by simp [w]
  have hn : e w 0 ≠ 0 := fun h ↦ one_ne_zero (hw.symm.trans ((hker w).mp h))
  have he (z : W) : e z 0 = e w 0 * f z 0 := by
    have h := (hker (z - f z 0 • w)).mpr (by simp [hw])
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero, mul_comm] at h
    exact h
  refine Eq.trans ?_ (integral_log_normSq_mul_linearCoord_mul_localDDC f hn hφ hc u v)
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [he z]

end LeanGeometry.Kahler
