module

import LeanGeometry.Bridges.Kahler.TestComplexHessianChange
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions Topology

variable {n k : ℕ} {U V : Opens (Fin n → ℂ)}
local notation "E" => (Fin n → ℂ)
variable {θ : 𝓓(U, (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)}
    {η : 𝓓(V, (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ)}
    {A : (Fin n → ℂ) → Fin n → ℂ} {f g : (Fin n → ℂ) → ℝ}

-- A volume-preserving linear symmetry of one chart.
example (L : E ≃L[ℂ] E) {x : E} (hk : k + 2 = n + n)
    (hd : |(L.toContinuousLinearMap.restrictScalars ℝ).det| = 1)
    (he : ∀ᶠ y in 𝓝 x, θ y =
      (θ (L y)).compContinuousLinearMap (L.toContinuousLinearMap.restrictScalars ℝ))
    (hf : f x = f (L x)) (v : Fin (k + 2) → E) :
    f x • testDDC U k θ x v = f (L x) • testDDC U k θ (L x) v := by
  have hi : (fderiv ℂ L x).IsInvertible := ⟨L, L.hasFDerivAt.fderiv.symm⟩
  have hr (y : E) : fderiv ℝ L y = L.toContinuousLinearMap.restrictScalars ℝ :=
    (L.hasFDerivAt.restrictScalars ℝ).fderiv
  have he' : ∀ᶠ y in 𝓝 x, θ y = (θ (L y)).compContinuousLinearMap (fderiv ℝ L y) := by
    simp_rw [hr]
    exact he
  rw [smul_testDDC_pullback hk L.contDiff.contDiffAt hi he' hf, hr, hd, one_smul]

open scoped ContDiff Manifold

-- A common function on the orbit space supplies the two weights.
example {Q : Type*} (p q : E → Q) (F : Q → ℝ) {S : Set E}
    (hk : k + 2 = n + n) (hs : MeasurableSet S) (hinj : InjOn A S)
    (hA : ∀ x ∈ S, IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω A x)
    (he : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, θ y = (η (A y)).compContinuousLinearMap (fderiv ℝ A y))
    (hp : ∀ x ∈ S, p x = q (A x)) (v : Fin (k + 2) → E) :
    (∫ x in S, F (p x) • testDDC U k θ x v) =
      ∫ y in A '' S, F (q y) • testDDC V k η y v := by
  refine setIntegral_smul_testDDC_pullback (f := F ∘ p) (g := F ∘ q) hk hs hinj
    (fun x hx ↦ (hA x hx).contMDiffAt.contDiffAt.of_le (by simp)) ?_ he
    (fun x hx ↦ congrArg F (hp x hx)) v
  intro x hx
  have h := (hA x hx).isInvertible_mfderiv (by simp)
  rw [mfderiv_eq_fderiv] at h
  exact h

assert_no_sorry smul_testDDC_pullback
assert_no_sorry integrableOn_smul_testDDC_pullback_iff
assert_no_sorry setIntegral_smul_testDDC_pullback

end LeanGeometry.Kahler
