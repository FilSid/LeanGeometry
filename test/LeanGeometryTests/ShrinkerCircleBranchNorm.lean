module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchNorm
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Kahler
open Filter Set MulAction KAWA
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    (hw : IsPositiveForm w) (u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0)
    (t : ℝ) (x : hw.circleLevel u hgen t)

local notation "E" => (Fin (n - 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "L" => (hw.circleLevel u hgen t)
local notation "Q" => (orbitRel.Quotient Circle L)

variable (C : hw.CircleQuotientChart u hgen t x)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E C.ρ)

example {D : Submodule ℂ E} (B : ReflectionCoordinates C.ρ D)
    (hD : letI := C.finite
      D ∈ (σ).reflectingHyperplanes) {z : E} (hz : z ∈ C.U) :
    ContinuousOn (C.branchNormSq B) C.V ∧
    C.branchNormSq B (C.proj z) = Complex.normSq (B.e z).1 ∧
    (∀ q ∈ C.V, C.branchNormSq B q = 0 ↔ q ∈ C.branch D) ∧
    ContinuousOn (fun q ↦ Real.log (C.branchNormSq B q)) (C.V \ C.branch D) :=
  ⟨C.continuousOn_branchNormSq B hD, C.branchNormSq_proj B hD hz,
    fun _ ↦ C.branchNormSq_eq_zero_iff B hD, C.continuousOn_log_branchNormSq B hD⟩

-- Every lift computes the same full ramification potential, even on intersections.
example {z : E} (hz : z ∈ C.U) :
    letI := C.finite
    ∀ B : ∀ D : ↥((σ).reflectingHyperplanes), ReflectionCoordinates C.ρ D.val,
      (∑ D : ↥((σ).reflectingHyperplanes), ((Nat.card (linearFixingSubgroup C.ρ D.val) : ℝ) - 1) *
        Real.log (C.branchNormSq (B D) (C.proj z))) =
      ∑ D : ↥((σ).reflectingHyperplanes), ((Nat.card (linearFixingSubgroup C.ρ D.val) : ℝ) - 1) *
        Real.log (Complex.normSq ((B D).e z).1) := by
  let := C.finite
  intro B
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [C.branchNormSq_proj (B D) D.property hz]

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.branchNormSq
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.branchNormSq_proj
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.continuousOn_branchNormSq
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.branchNormSq_eq_zero_iff
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.continuousOn_log_branchNormSq
