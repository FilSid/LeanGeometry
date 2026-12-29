module

import LeanGeometry.Geometry.Kahler.DiracDolbeaultChange
import Mathlib.Util.AssertNoSorry

open Matrix Filter LeanGeometry.Kahler LeanGeometry.Exterior
open scoped Matrix.Norms.Elementwise Topology

variable {n : ℕ} {z : Fin n → ℂ} {H : (Fin n → ℂ) → Fin n → ℂ}
    {G K : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}

local notation "J" => (fun y ↦ LinearMap.toMatrix' (ContinuousLinearMap.toLinearMap (fderiv ℂ H y)))

example {ι κ : Type*} [Fintype ι] [Fintype κ] {A : (Fin n → ℂ) → Matrix κ ι ℂ}
    {u : (Fin n → ℂ) → ι → ℂ} {v : (Fin n → ℂ) → κ → ℂ}
    (hH : DifferentiableAt ℂ H z) (hJ : IsUnit (J z)) (hA : DifferentiableAt ℂ A z)
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v (H z))
    (hvu : ∀ᶠ y in 𝓝 z, v (H y) = A y *ᵥ u y) (hG : G z = (J z)ᴴ * K (H z) * J z)
    (i : Fin n) :
    raisedBar K i v (H z) = ∑ j, J z i j • (A z *ᵥ raisedBar G j u z) :=
  raisedBar_change_mulVec hH hJ hA hu hv hvu hG i

variable {u v : (Fin n → ℂ) → Finset (Fin n) → ℂ}

example (hH : ContDiffAt ℂ 2 H z) (hJ : IsUnit (J z))
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v (H z))
    (hvu : ∀ᶠ y in 𝓝 z, v (H y) = lift (J y) *ᵥ u y)
    (hG : G z = (J z)ᴴ * K (H z) * J z) (i : Fin n) :
    raisedBar K i v (H z) = ∑ j, J z i j • (lift (J z) *ᵥ raisedBar G j u z) :=
  raisedBar_change hH hJ hu hv hvu hG i

example (hH : ContDiffAt ℂ 2 H z) (hJ : IsUnit (J z))
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v (H z))
    (hvu : ∀ᶠ y in 𝓝 z, v (H y) = lift (J y) *ᵥ u y)
    (hG : G z = (J z)ᴴ * K (H z) * J z) :
    polyDolbeault K v (H z) = lift (J z) *ᵥ polyDolbeault G u z :=
  polyDolbeault_change hH hJ hu hv hvu hG

assert_no_sorry raisedBar_change_mulVec
assert_no_sorry raisedBar_change
assert_no_sorry polyDolbeault_change
