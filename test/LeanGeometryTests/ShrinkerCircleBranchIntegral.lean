module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchIntegral
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Set KAWA MulAction Filter MeasureTheory
open scoped Manifold ContDiff Topology Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (m + 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)

local notation "V" => (Fin m → ℂ)

-- Use the same choice of sheets for all compatible tests, with the
-- actual order of the stabilizer at every selected representative.
example :
    letI := C.finite
    let B := ramificationCoordinates C.ρ C.injective
    let π := fun d (p : V) ↦ C.proj ((B d).tangentEquiv.symm p : E)
    ∃ S : ((ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes) → Set V,
      (∀ d, MeasurableSet (S d) ∧ InjOn (π d) (S d) ∧
        (∀ p ∈ S d, Nat.card (orbitStabilizer (π d p)) = Nat.card (linearFixingSubgroup C.ρ d.val))) ∧
      ∀ θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ),
        (∀ (g : H) (z : E), z ∈ C.U →
          θ z = (θ (C.ρ g z)).compContinuousLinearMap ((C.ρ g).restrictScalars ℝ)) →
        C.ramificationPairing θ =
          ∑ d, (1 - 1 / (Nat.card (linearFixingSubgroup C.ρ d.val) : ℝ)) •
            ∫ p in S d, θ ((B d).tangentEquiv.symm p : E)
              (fun i ↦ ((B d).tangentEquiv.symm (complexFrame m i) : E)) := by
  let := C.finite
  intro B π
  obtain ⟨S, hs, hi⟩ := C.exists_ramificationPairing_eq_sum_setIntegral
  exact ⟨S, fun d ↦ ⟨(hs d).1, (hs d).2.2.1, fun p h ↦ ((hs d).2.2.2.2 p h).1⟩, hi⟩

assert_no_sorry integral_eq_setIntegral_of_injOn_branch_proj
assert_no_sorry card_tangent_translates_mem
assert_no_sorry exists_setIntegral_branch_representatives
assert_no_sorry branch_order_and_coordinates
assert_no_sorry exists_ramificationPairing_eq_sum_setIntegral

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
