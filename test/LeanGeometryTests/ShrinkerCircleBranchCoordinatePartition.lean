module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchCoordinatePartition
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
    (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (m + 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)

local notation "V" => (Fin m → ℂ)

open Function

local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

-- Choose a single family of ordinary charts for every ambient
-- representative on this chart. Compare with any other family.
example :
    letI := C.finite
    let I := ↥(ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes
    let b := fun d : I ↦ (ramificationCoordinates C.ρ C.injective d).tangentEquiv
    let P := (d : I) → C.BranchCoordinatePartition d.val (b d)
    ∃ T : P, ∀ (F : Q → Y) (R : Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ)
      (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ)),
      (∀ z ∈ C.liftedOverlap C, DifferentiableAt ℝ (F ∘ C.proj) z) →
      (∀ z ∈ C.liftedOverlap C, θ z =
        (R (F (C.proj z))).compContinuousLinearMap (fderiv ℝ (F ∘ C.proj) z)) →
      let g := fun (S : P) d i ↦ branchCoordinateDensity ((S d).inv i) F R
      (∀ d, Summable (fun i ↦ ‖∫ p in (T d).piece i, g T d i p‖)) ∧
      (∀ S : P, (∀ d i, ∀ p ∈ (S d).W i, DifferentiableAt ℝ (F ∘ (S d).inv i) p) →
        ∀ d, (∑' i, ∫ p in (T d).piece i, g T d i p) =
          ∑' i, ∫ p in (S d).piece i, g S d i p) ∧
      C.ramificationPairing θ =
        ∑ d, (1 - 1 / (Nat.card (linearFixingSubgroup C.ρ d.val) : ℝ)) •
          ∑' i, ∫ p in (T d).piece i, g T d i p := by
  let := C.finite
  intro I b P
  have h (d : I) := C.exists_branchCoordinatePartition (Y := Y) d.val (b d) d.property
  choose T ht using h
  refine ⟨T, ?_⟩
  intro F R θ hF hθ g
  have hd := fun d ↦ ht d F hF
  obtain ⟨-, hs, he⟩ := C.ramificationPairing_eq_sum_branchCoordinatePartition F R θ hF hθ T hd
  refine ⟨hs, ?_, he⟩
  intro S hS d
  have hf := (integral_log_normSq_ramificationProduct_smul_testDDC C.ρ
    (ramificationCoordinates C.ρ C.injective) θ).2.1 d
  exact (T d).tsum_eq F R (S d) d.property θ hF hθ (hd d) (hS d) hf

assert_no_sorry exists_branchCoordinatePartition
assert_no_sorry BranchCoordinatePartition.integral_eq_tsum
assert_no_sorry ramificationPairing_eq_sum_branchCoordinatePartition
assert_no_sorry BranchCoordinatePartition.tsum_eq

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
