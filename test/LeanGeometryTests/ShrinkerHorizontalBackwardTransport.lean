module

import LeanGeometry.Geometry.Kahler.HorizontalBackwardTransport
import Mathlib.Util.AssertNoSorry

/-! The antiholomorphic derivative is natural under holomorphic maps. -/

open LeanGeometry.Kahler
open KAWA Matrix Complex Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

example {P Q : V → M} {F : V → V} {z : V}
    (hP : DifferentiableAt ℝ P z) (hQ : DifferentiableAt ℝ Q (F z))
    (hF : ContDiffAt ℂ 2 F z)
    (he : ∀ᶠ x in 𝓝 z, let J := LinearMap.toMatrix' (fderiv ℂ F x).toLinearMap
      J * P x = Q (F x) * J) (v u : V) :
    fderiv ℂ F z (wirtingerBar P z v *ᵥ u) =
      wirtingerBar Q (F z) (fderiv ℂ F z v) *ᵥ fderiv ℂ F z u :=
  wirtingerBar_intertwine hP hQ hF he v u

assert_no_sorry LeanGeometry.Kahler.wirtingerBar_intertwine
