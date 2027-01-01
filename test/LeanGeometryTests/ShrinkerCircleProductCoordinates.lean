module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleProductCoordinates
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Set KAWA MulAction MeasureTheory
open scoped Manifold ContDiff Topology Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (m + 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

-- Use the common coordinates in the ramification pairing for the product map.
example :
    letI := C.finite
    let I := ↥(ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes
    let b := fun d : I ↦ (ramificationCoordinates C.ρ C.injective d).tangentEquiv
    ∃ T : ∀ d : I, C.BranchCoordinatePartition d.val (b d), ∀ (φ : Q → ℝ) (P : Q → Y)
      (R : ℝ × Y → (ℝ × Y) [⋀^Fin (m + m)]→L[ℝ] ℂ)
      (θ : 𝓓(C.liftedOverlap C, E [⋀^Fin (m + m)]→L[ℝ] ℂ)),
      (∀ z ∈ C.liftedOverlap C, DifferentiableAt ℝ (φ ∘ C.proj) z) →
      (∀ z ∈ C.liftedOverlap C, DifferentiableAt ℝ (P ∘ C.proj) z) →
      let F := fun q ↦ (φ q, P q)
      (∀ z ∈ C.liftedOverlap C, θ z =
        (R (F (C.proj z))).compContinuousLinearMap (fderiv ℝ (F ∘ C.proj) z)) →
      C.ramificationPairing θ =
        ∑ d, (1 - 1 / (Nat.card (linearFixingSubgroup C.ρ d.val) : ℝ)) •
          ∑' i, ∫ p in (T d).piece i, branchCoordinateDensity ((T d).inv i) F R p := by
  let := C.finite
  intro I b
  obtain ⟨T, ht⟩ := C.exists_branchCoordinatePartitions_prod (Y := Y)
  refine ⟨T, ?_⟩
  intro φ P R θ hφ hP F hθ
  have hF : ∀ z ∈ C.liftedOverlap C, DifferentiableAt ℝ (F ∘ C.proj) z :=
    fun z hz ↦ (hφ z hz).prodMk (hP z hz)
  refine (C.ramificationPairing_eq_sum_branchCoordinatePartition F R θ hF hθ T ?_).2.2
  intro d i p hp
  obtain ⟨h₁, h₂⟩ := ht φ P hφ hP d i p hp
  exact h₁.prodMk h₂

assert_no_sorry exists_branchCoordinatePartitions_prod

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
