module

import LeanGeometry.Geometry.Kahler.FrameFlow
import LeanGeometry.Geometry.Kahler.CanonicalFrame
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler Filter
open scoped Topology

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)

example (m : ℕ) (r : ℝ) (s : V → ℂ) (F : ℝ → V → V)
    (A : V → V) {z : V} (hs : DifferentiableAt ℂ s z) (hn : s z ≠ 0)
    (h0 : F 0 =ᶠ[𝓝 z] id)
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (0,z))
    (hh : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℂ (F t) z)
    (ha : DifferentiableAt ℂ A z)
    (h : ∀ᶠ y in 𝓝 z, HasDerivAt (fun t ↦ F t y) (A y) 0)
    (he : ∀ᶠ t in 𝓝 (0 : ℝ), s (F t z) = (Real.exp (r * t) : ℂ) *
      (LinearMap.toMatrix' (fderiv ℂ (F t) z).toLinearMap).det ^ m * s z) :
    fderiv ℂ s⁻¹ z (A z) + (m : ℂ) *
      (LinearMap.toMatrix' (fderiv ℂ A z).toLinearMap).trace * s⁻¹ z =
        ((-r : ℝ) : ℂ) * s⁻¹ z :=
  canonical_eigen_of_anticanonical m r s A hs hn
    (anticanonical_derivative m r s F A hs h0 hF hh ha h he)

assert_no_sorry LeanGeometry.Kahler.anticanonical_derivative
