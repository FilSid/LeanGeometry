module

import LeanGeometry.Bridges.Kahler.PairedWedgeChange
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler

open MeasureTheory Set
open ContinuousAlternatingMap (pairedWedge)

variable {n k : ℕ}
local notation "E" => (Fin n → ℂ)
local notation "μ₀" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)

variable {W W' : (Fin n → ℂ) → (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    {θ η : (Fin n → ℂ) → (Fin n → ℂ) [⋀^Fin k]→L[ℝ] ℂ}
    {A : (Fin n → ℂ) → Fin n → ℂ}

open TopologicalSpace
open scoped Distributions ContDiff Manifold

-- A linear symmetry acting on a real two-form and a compactly supported test.
example {U : Opens E} (φ : 𝓓(U, E [⋀^Fin k]→L[ℝ] ℂ)) (L : E ≃L[ℂ] E) {x : E}
    (hk : 2 + k = n + n)
    (hW : W x = (W (L x)).compContinuousLinearMap (L.toContinuousLinearMap.restrictScalars ℝ))
    (hφ : φ x = (φ (L x)).compContinuousLinearMap (L.toContinuousLinearMap.restrictScalars ℝ))
    (v : Fin (2 + k) → E) :
    pairedWedge μ₀ (μ₀).continuous₂ (W x) (φ x) v =
      |(L.toContinuousLinearMap.restrictScalars ℝ).det| •
        pairedWedge μ₀ (μ₀).continuous₂ (W (L x)) (φ (L x)) v := by
  have hi : (fderiv ℂ L x).IsInvertible := ⟨L, L.hasFDerivAt.fderiv.symm⟩
  have hr : fderiv ℝ L x = L.toContinuousLinearMap.restrictScalars ℝ :=
    (L.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [← hr] at hW hφ ⊢
  exact pairedWedge_pullback (W := W) (W' := W) (θ := φ) (η := φ)
    hk L.contDiff.contDiffAt hi hW hφ v

-- The forms are only compared on the sheet, even when their supports extend beyond it.
example {U V : Opens E} (φ : 𝓓(U, E [⋀^Fin k]→L[ℝ] ℂ)) (ψ : 𝓓(V, E [⋀^Fin k]→L[ℝ] ℂ))
    {S : Set E} (hk : 2 + k = n + n) (hs : MeasurableSet S) (hinj : InjOn A S)
    (hA : ∀ x ∈ S, IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω A x)
    (hW : ∀ x ∈ S, W x = (W' (A x)).compContinuousLinearMap (fderiv ℝ A x))
    (hφ : ∀ x ∈ S, φ x = (ψ (A x)).compContinuousLinearMap (fderiv ℝ A x))
    (v : Fin (2 + k) → E) :
    let F := fun x ↦ pairedWedge μ₀ (μ₀).continuous₂ (W x) (φ x) v
    let G := fun y ↦ pairedWedge μ₀ (μ₀).continuous₂ (W' y) (ψ y) v
    (IntegrableOn F S ↔ IntegrableOn G (A '' S)) ∧
      (∫ x in S, F x) = ∫ y in A '' S, G y := by
  have hd : ∀ x ∈ S, ContDiffAt ℂ 2 A x :=
    fun x hx ↦ (hA x hx).contMDiffAt.contDiffAt.of_le (by simp)
  have hi : ∀ x ∈ S, (fderiv ℂ A x).IsInvertible := by
    intro x hx
    have h := (hA x hx).isInvertible_mfderiv (by simp)
    rw [mfderiv_eq_fderiv] at h
    exact h
  exact ⟨integrableOn_pairedWedge_pullback_iff hk hs hinj hd hi hW hφ v,
    setIntegral_pairedWedge_pullback hk hs hinj hd hi hW hφ v⟩

end LeanGeometry.Kahler

assert_no_sorry LeanGeometry.Kahler.pairedWedge_pullback
assert_no_sorry LeanGeometry.Kahler.integrableOn_pairedWedge_pullback_iff
assert_no_sorry LeanGeometry.Kahler.setIntegral_pairedWedge_pullback
