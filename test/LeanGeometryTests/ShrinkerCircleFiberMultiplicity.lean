module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleFiberMultiplicity
import LeanGeometry.Bridges.Kahler.PoincareLelongRamification
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction MeasureTheory
open scoped Manifold ContDiff

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (m + 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E C.ρ)

example {z : E} (hz : z ∈ C.U) :
    Nat.card {y : E // y ∈ C.U ∧ C.proj y = C.proj z} * Nat.card ((σ).stabilizer z) =
        Nat.card H ∧
    Nat.card {y : E // y ∈ C.U ∧ C.proj y = C.proj z} *
      Nat.card (orbitStabilizer (C.proj z)) = Nat.card H :=
  ⟨C.card_proj_fiber_mul_card_stabilizer hz, C.card_proj_fiber_mul_card_orbitStabilizer hz⟩

-- Use precisely the tangential coordinates in the full ramification pairing.
example (D : Submodule ℂ E) (hD : letI := C.finite
    D ∈ (σ).reflectingHyperplanes) :
    letI := C.finite
    let B := ramificationCoordinates C.ρ C.injective ⟨D, hD⟩
    let r := Nat.card (linearFixingSubgroup C.ρ D)
    1 < r ∧ ∀ᵐ p : Fin m → ℂ, (B.tangentEquiv.symm p : E) ∈ C.U →
      ((r : ℝ) - 1) * Nat.card {y : E // y ∈ C.U ∧
        C.proj y = C.proj (B.tangentEquiv.symm p : E)} / Nat.card H = 1 - 1 / (r : ℝ) := by
  let := C.finite
  intro B r
  exact ⟨one_lt_card_linearFixingSubgroup C.ρ D hD,
    C.ae_ramification_coeff_tangent D B.tangentEquiv⟩

assert_no_sorry card_proj_fiber_mul_card_stabilizer
assert_no_sorry card_proj_fiber_mul_card_orbitStabilizer
assert_no_sorry ramification_coeff_of_stabilizer_eq
assert_no_sorry ae_ramification_coeff
assert_no_sorry ae_ramification_coeff_tangent

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
