module

import LeanGeometry.Geometry.Complex.TangentRepresentation
import LeanGeometry.Bridges.Kahler.ShrinkerCircleQuotientChartData
import LeanGeometry.Bridges.Kahler.PoincareLelongRamification
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction MeasureTheory
open scoped Manifold ContDiff

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (m + 1) → ℂ)
local notation "V" => (Fin m → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E C.ρ)

example :
    letI := C.finite
    ∀ d : (σ).reflectingHyperplanes,
      let B := (ramificationCoordinates C.ρ C.injective d).tangentEquiv
      ∃ τ : ContRepresentation ℂ H V,
        (∀ g z, (B.symm (τ g z) : E) = C.ρ g (B.symm z : E)) ∧
        (IsOpen {z | (ContRepresentation.toRepresentation ℂ H V τ).stabilizer z =
          linearFixingSubgroup C.ρ d.val} ∧
          Dense {z | (ContRepresentation.toRepresentation ℂ H V τ).stabilizer z =
            linearFixingSubgroup C.ρ d.val}) ∧
        (∀ᵐ z ∂MeasureTheory.volume, (ContRepresentation.toRepresentation ℂ H V τ).stabilizer z =
          linearFixingSubgroup C.ρ d.val) := by
  let := C.finite
  intro d B
  obtain ⟨τ, hτ⟩ := exists_tangentRepresentation C.ρ d.property B
  exact ⟨τ, hτ, isOpen_dense_stabilizer_tangentRepresentation C.ρ B hτ,
    ae_stabilizer_tangentRepresentation C.ρ B hτ⟩

assert_no_sorry exists_tangentRepresentation
assert_no_sorry stabilizer_tangentRepresentation
assert_no_sorry isOpen_dense_stabilizer_tangentRepresentation
assert_no_sorry ae_stabilizer_tangentRepresentation

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
