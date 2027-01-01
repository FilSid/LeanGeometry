module

public import LeanGeometry.Bridges.Kahler.ComplexFrame
public import LeanGeometry.Bridges.Kahler.WeakComplexHessianForm
import LeanGeometry.Bridges.Kahler.NormalAreaForm
import LeanGeometry.Bridges.Kahler.ComplexTopForm
import LeanGeometry.Analysis.TestFunctionPairing
import TauCeti.Topology.Algebra.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! # The complex Hessian of a logarithm on complementary test forms -/

public section
namespace LeanGeometry.ReflectionCoordinates

open Kahler KAWA MeasureTheory TopologicalSpace TestFunction
open ContinuousAlternatingMap (pairedWedge pairedWedge_smul_left)
open scoped Distributions ContDiff

variable {m : ℕ} {H : Type*} [Group H]
    {ρ : ContRepresentation ℂ H (Fin (m + 1) → ℂ)}
    {D : Submodule ℂ (Fin (m + 1) → ℂ)} (B : ReflectionCoordinates ρ D)
local notation "V" => (Fin (m + 1) → ℂ)
local notation "T" => (Fin m → ℂ)
local notation "F" => (V [⋀^Fin (m + m)]→L[ℝ] ℂ)
local notation "μ" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)
local notation "v" => (complexFrame (m + 1) ∘
  Fin.cast (Eq.symm (add_add_add_comm m 1 m 1)))

variable {Ω : Opens (Fin (m + 1) → ℂ)}

/-- In adapted coordinates the inverse Jacobian cancels the normal
area form, leaving the restriction in the complex orientation. -/
private theorem normalArea_wedge_tangent (a : D ≃L[ℂ] T) (ℓ : V →L[ℝ] ℂ)
    (hℓ : ∀ z, ℓ z = (B.e z).1) (A : F) :
    |(LinearMap.det ((B.normalCoordEquiv a).restrictScalars ℝ : V →ₗ[ℝ] V))⁻¹| •
      pairedWedge μ (μ).continuous₂ (normalAreaForm ℓ) A
        (v ∘ Fin.cast (Nat.add_comm 2 (m + m))) =
      A (fun i ↦ (a.symm (complexFrame m i) : V)) := by
  obtain ⟨hu, hv, ht, he⟩ := B.normalCoordEquiv_symm_complexFrame a
  rw [abs_inv_det_smul_topForm (by omega), ← Function.comp_assoc, he]
  exact pairedWedge_normalAreaForm_apply_vecCons_vecCons ℓ A _ _ _
    ((hℓ _).trans hu) ((hℓ _).trans hv) (fun i ↦ (hℓ _).trans (ht i))

private theorem integral_log_normSq_fst_smul_testDDC_const (a : D ≃L[ℂ] T)
    (φ : 𝓓(Ω, ℝ)) (A : F) :
    let ψ := postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ A) φ
    let R := fun p : T ↦ ψ (a.symm p : V) (fun i ↦ (a.symm (complexFrame m i) : V))
    let L := fun z ↦ Real.log (Complex.normSq (B.e z).1) • testDDC Ω (m + m) ψ z v
    Integrable L ∧ Integrable R ∧ (∫ z, L z) = (2 * Real.pi) • ∫ p, R p := by
  intro ψ R L
  let ℓ : V →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℂ D).comp (B.e.toContinuousLinearMap.restrictScalars ℝ)
  let d := |(LinearMap.det ((B.normalCoordEquiv a).restrictScalars ℝ : V →ₗ[ℝ] V))⁻¹|
  let s := ∫ p : T, φ (a.symm p : V)
  let W := (2 * Real.pi * s * d) • normalAreaForm ℓ
  have hφ : ContDiff ℝ 2 (φ : V → ℝ) := φ.contDiff.of_le (by simp)
  have hc := φ.hasCompactSupport
  have h (u w : V) :
      Integrable (fun z ↦ Real.log (Complex.normSq (B.e z).1) * localDDC φ z ![u,w]) ∧
      (∫ z, Real.log (Complex.normSq (B.e z).1) * localDDC φ z ![u,w]) = W ![u,w] := by
    refine ⟨B.integrable_log_normSq_fst_mul_localDDC hφ hc u w, ?_⟩
    rw [B.integral_log_normSq_fst_mul_localDDC hφ hc,
      B.hyperplaneIntegral_eq a hφ hc]
    simp only [W, ContinuousAlternatingMap.smul_apply, normalAreaForm_apply, smul_eq_mul]
    change 2 * Real.pi * (d * ((star (ℓ u) * ℓ w).im * s)) = _
    ring
  let t := fun i ↦ (a.symm (complexFrame m i) : V)
  have hR : R = fun p : T ↦ φ (a.symm p : V) • A t := rfl
  have hL : L = fun z ↦ Real.log (Complex.normSq (B.e z).1) •
      pairedWedge μ (μ).continuous₂ (localDDC φ z) A
        (v ∘ Fin.cast (Nat.add_comm 2 (m + m))) := by
    funext z
    exact congrArg (Real.log (Complex.normSq (B.e z).1) • ·) (testDDC_smul_const φ A z v)
  obtain ⟨hi, he⟩ := integral_smul_pairedWedge_localDDC (W := W) h A
    (v ∘ Fin.cast (Nat.add_comm 2 (m + m)))
  rw [hR, hL]
  refine ⟨hi, (B.integrable_hyperplane_slice a hφ.continuous hc).smul_const _, ?_⟩
  rw [he, integral_smul_const]
  unfold W d
  rw [pairedWedge_smul_left, ContinuousAlternatingMap.smul_apply, mul_smul, mul_smul,
    B.normalArea_wedge_tangent a ℓ (fun _ ↦ rfl)]

/-- Poincaré–Lelong on one reflecting hyperplane against a general
complementary form. The right side integrates its pullback along the
tangential parametrization, without restricting the support away from
other components. -/
theorem integral_log_normSq_fst_smul_testDDC (a : D ≃L[ℂ] T) (η : 𝓓(Ω, F)) :
    let R := fun p : T ↦ η (a.symm p : V) (fun i ↦ (a.symm (complexFrame m i) : V))
    let L := fun z ↦ Real.log (Complex.normSq (B.e z).1) • testDDC Ω (m + m) η z v
    Integrable L ∧ Integrable R ∧ (∫ z, L z) = (2 * Real.pi) • ∫ p, R p := by
  let L : 𝓓(Ω, F) →ₗ[ℝ] (V → ℂ) :=
    { toFun := fun ψ z ↦ Real.log (Complex.normSq (B.e z).1) • testDDC Ω (m + m) ψ z v
      map_add' := by
        intro α β
        rw [map_add]
        funext z
        exact smul_add _ (testDDC Ω (m + m) α z v) (testDDC Ω (m + m) β z v)
      map_smul' := by
        intro c α
        rw [map_smul]
        funext z
        exact smul_comm _ c (testDDC Ω (m + m) α z v) }
  let M : 𝓓(Ω, F) →ₗ[ℝ] (T → ℂ) :=
    { toFun := fun ψ p ↦ ψ (a.symm p : V) (fun i ↦ (a.symm (complexFrame m i) : V))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact integral_eq_smul_integral_of_toSpanSingleton L M (2 * Real.pi)
    (B.integral_log_normSq_fst_smul_testDDC_const a) η

end LeanGeometry.ReflectionCoordinates
