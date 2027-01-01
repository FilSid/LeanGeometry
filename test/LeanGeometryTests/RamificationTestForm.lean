module

import LeanGeometry.Bridges.Kahler.RamificationTestForm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler

open KAWA MeasureTheory Complex

variable {m : ℕ} {H : Type*} [Group H] [Finite H]
    (ρ : ContRepresentation ℂ H (Fin (m + 1) → ℂ))
    (B : ∀ D : ↥((ContRepresentation.toRepresentation ℂ H
      (Fin (m + 1) → ℂ) ρ).reflectingHyperplanes), ReflectionCoordinates ρ D.val)
local notation "V" => (Fin (m + 1) → ℂ)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H V ρ)
local notation "𝒜" => (Representation.reflectingHyperplanes σ)

example {T : V → ℂ} {S : 𝒜 → ℂ}
    (h : ∀ D : 𝒜, Integrable (fun z ↦ Real.log (normSq ((B D).e z).1) • T z) ∧
      (∫ z, Real.log (normSq ((B D).e z).1) • T z) = (2 * Real.pi) • S D) :
    Integrable (fun z ↦ Real.log (normSq (ramificationProduct ρ B z)) • T z) ∧
    (∫ z, Real.log (normSq (ramificationProduct ρ B z)) • T z) =
      (2 * Real.pi) • ∑ D : 𝒜, ((Nat.card (linearFixingSubgroup ρ D.val) : ℝ) - 1) • S D :=
  integral_log_normSq_ramificationProduct_smul ρ B (T := T) (S := S) h

-- Test the formula with a directional Hessian and an arbitrary complex coefficient.
example {φ : V → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u v : V) (b : ℂ) :
    Integrable (fun z ↦ Real.log (normSq (ramificationProduct ρ B z)) •
      (localDDC φ z ![u,v] • b)) ∧
    (∫ z, Real.log (normSq (ramificationProduct ρ B z)) • (localDDC φ z ![u,v] • b)) =
      (2 * Real.pi) • ∑ D : 𝒜, ((Nat.card (linearFixingSubgroup ρ D.val) : ℝ) - 1) •
        ((B D).hyperplaneIntegral φ u v • b) := by
  refine integral_log_normSq_ramificationProduct_smul ρ B
    (T := fun z ↦ localDDC φ z ![u,v] • b) (S := fun D ↦ (B D).hyperplaneIntegral φ u v • b) ?_
  intro D
  simp only [← mul_smul]
  refine ⟨((B D).integrable_log_normSq_fst_mul_localDDC hφ hc u v).smul_const b, ?_⟩
  rw [integral_smul_const, (B D).integral_log_normSq_fst_mul_localDDC hφ hc u v]

open TopologicalSpace
open scoped Distributions

example
    {Ω : Opens V} (η : 𝓓(Ω, V [⋀^Fin (m + m)]→L[ℝ] ℂ)) :
    let v := complexFrame (m + 1) ∘ Fin.cast (Eq.symm (add_add_add_comm m 1 m 1))
    let R := fun (D : 𝒜) (p : Fin m → ℂ) ↦
      η ((B D).tangentEquiv.symm p : V)
        (fun i ↦ ((B D).tangentEquiv.symm (complexFrame m i) : V))
    let L := fun z ↦ Real.log (normSq (ramificationProduct ρ B z)) • testDDC Ω (m + m) η z v
    Integrable L ∧ (∀ D, Integrable (R D)) ∧
      (∫ z, L z) = (2 * Real.pi) • ∑ D : 𝒜,
        ((Nat.card (linearFixingSubgroup ρ D.val) : ℝ) - 1) • ∫ p, R D p :=
  integral_log_normSq_ramificationProduct_smul_testDDC ρ B η

assert_no_sorry integral_log_normSq_ramificationProduct_smul
assert_no_sorry integral_log_normSq_ramificationProduct_smul_testDDC

end LeanGeometry.Kahler
