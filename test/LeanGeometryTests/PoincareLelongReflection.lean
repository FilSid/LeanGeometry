module

import LeanGeometry.Bridges.Kahler.PoincareLelongReflection
import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchModel
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Kahler MeasureTheory KAWA Complex
open scoped ContDiff Manifold Distributions

variable {m : ℕ}
local notation "V" => (Fin (m + 1) → ℂ)
local notation "T" => (Fin m → ℂ)

section

variable {H : Type*} [Group H]
    {ρ : ContRepresentation ℂ H (Fin (m + 1) → ℂ)} {D : Submodule ℂ (Fin (m + 1) → ℂ)}
    (B : ReflectionCoordinates ρ D) {φ : (Fin (m + 1) → ℂ) → ℝ}

noncomputable example : D ≃L[ℂ] T := B.tangentEquiv

example (a : D ≃L[ℂ] T) (z : V) :
    B.normalCoordEquiv a z = Fin.cons (B.e z).1 (a (B.e z).2) :=
  B.normalCoordEquiv_apply a z

example (a : D ≃L[ℂ] T) (z : V) (y : T) :
    B.normalCoordEquiv a z 0 = (B.e z).1 ∧
      (B.normalCoordEquiv a).symm (Fin.cons (0 : ℂ) y) = (a.symm y : V) :=
  ⟨B.normalCoordEquiv_zero a z, B.normalCoordEquiv_symm_cons_zero a y⟩

example : LocallyIntegrable (fun z : V ↦ Real.log (normSq (B.e z).1)) :=
  B.locallyIntegrable_log_normSq_fst

include B in
example (a : D ≃L[ℂ] T) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun y : T ↦ φ (a.symm y : V)) :=
  B.integrable_hyperplane_slice a hφ hc

example (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u v : V) :
    Integrable (fun z : V ↦ Real.log (normSq (B.e z).1) * localDDC φ z ![u,v]) :=
  B.integrable_log_normSq_fst_mul_localDDC hφ hc u v

example (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u v : V) :
    (∫ z : V, Real.log (normSq (B.e z).1) * localDDC φ z ![u,v]) =
      2 * Real.pi * B.hyperplaneIntegral φ u v :=
  B.integral_log_normSq_fst_mul_localDDC hφ hc u v

example (a b : D ≃L[ℂ] T) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u v : V) :
    |(LinearMap.det ((B.normalCoordEquiv a).restrictScalars ℝ : V →ₗ[ℝ] V))⁻¹| *
        ((star (B.e u).1 * (B.e v).1).im * ∫ y : T, φ (a.symm y : V)) =
      |(LinearMap.det ((B.normalCoordEquiv b).restrictScalars ℝ : V →ₗ[ℝ] V))⁻¹| *
        ((star (B.e u).1 * (B.e v).1).im * ∫ y : T, φ (b.symm y : V)) :=
  (B.hyperplaneIntegral_eq a hφ hc u v).symm.trans (B.hyperplaneIntegral_eq b hφ hc u v)

end

section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯)
    (hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (I • hw.chartGradient f q (q.val b)) 0)
    (t : ℝ) (x : hw.circleLevel f hgen t)
    (C : hw.CircleQuotientChart f hgen t x) (D : Submodule ℂ (Fin (m + 1) → ℂ))
    (P : C.BranchPowerChart D)

-- Evaluate the branch logarithm against tests supported in the power chart
-- written in the original vector space via the inverse reflection coordinates.
example (ψ : 𝓓(⟨P.B.e ⁻¹' (P.B.powerMap '' P.U),
    P.isOpen_target.preimage P.B.e.continuous⟩, ℝ)) (u v : V) :
    (∫ z : V, Real.log (normSq (P.B.e z).1) * localDDC ψ z ![u,v]) =
      2 * Real.pi * P.B.hyperplaneIntegral ψ u v :=
  P.B.integral_log_normSq_fst_mul_localDDC (ψ.contDiff.of_le (by simp))
    ψ.hasCompactSupport u v

end

assert_no_sorry LeanGeometry.ReflectionCoordinates.tangentEquiv
assert_no_sorry LeanGeometry.ReflectionCoordinates.normalCoordEquiv
assert_no_sorry LeanGeometry.ReflectionCoordinates.normalCoordEquiv_apply
assert_no_sorry LeanGeometry.ReflectionCoordinates.normalCoordEquiv_zero
assert_no_sorry LeanGeometry.ReflectionCoordinates.normalCoordEquiv_symm_cons_zero
assert_no_sorry LeanGeometry.ReflectionCoordinates.hyperplaneIntegral
assert_no_sorry LeanGeometry.ReflectionCoordinates.locallyIntegrable_log_normSq_fst
assert_no_sorry LeanGeometry.ReflectionCoordinates.integrable_log_normSq_fst_mul_localDDC
assert_no_sorry LeanGeometry.ReflectionCoordinates.integrable_hyperplane_slice
assert_no_sorry LeanGeometry.ReflectionCoordinates.integral_log_normSq_fst_mul_localDDC
assert_no_sorry LeanGeometry.ReflectionCoordinates.hyperplaneIntegral_eq
