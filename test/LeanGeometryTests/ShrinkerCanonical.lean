module

import LeanGeometry.Geometry.Kahler.CanonicalDensity
import Mathlib.Util.AssertNoSorry

/-! Test the determinant convention and the root exponent for any positive power. -/

open LeanGeometry.Kahler KAWA
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V" => (Fin n → ℂ)

example (m : ℕ) (hm : 0 < m) (τ : Chart n X → V → ℂ)
    (hτ : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (τ e) z)
    (hn : ∀ (e : Chart n X) z, z ∈ e.val.target → τ e z ≠ 0)
    (hc : ∀ (e g : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ g.val.source →
      τ e z = τ g (g.val (e.val.symm z)) *
        (LinearMap.toMatrix' (fderiv ℂ (g.val ∘ e.val.symm) z).toLinearMap).det ^ m) :
    ∃ Ω : PositiveVolume n X, ricciVolume Ω = 0 ∧
      ∀ e z, z ∈ e.val.target → Ω.density e z ^ m = Complex.normSq (τ e z) := by
  obtain ⟨Ω, hric, hlog⟩ := exists_canonical_density m hm τ hτ hn hc
  refine ⟨Ω, hric, fun e z hz ↦ ?_⟩
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [← Real.exp_log (Ω.positive e z hz), hlog e z hz, ← Real.exp_nat_mul, ← mul_div_assoc,
    mul_div_cancel_left₀ _ hm', Real.exp_log (Complex.normSq_pos.mpr (hn e z hz))]

assert_no_sorry LeanGeometry.Kahler.exists_canonical_density
