module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleWeightedBranchDensity
import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchCoordinatePartition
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
    {t : ℝ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

local notation "V" => (Fin m → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

assert_no_sorry branchCoordinateDensity_prod

example {x : hw.circleLevel u hgen t} {C : hw.CircleQuotientChart u hgen t x}
    {D : Submodule ℂ (Fin (m + 1) → ℂ)} {B : D ≃L[ℂ] V}
    (T : C.BranchCoordinatePartition D B) (i : ℕ) (φ : Q → ℝ) (P : Q → Y)
    (R : Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ)
    (hφ : ∀ p ∈ T.W i, DifferentiableAt ℝ (φ ∘ T.inv i) p)
    (hP : ∀ p ∈ T.W i, DifferentiableAt ℝ (P ∘ T.inv i) p) :
    (∫ p in T.piece i, branchCoordinateDensity (T.inv i) (fun q ↦ (φ q, P q))
      (fun y : ℝ × Y ↦ y.1 • (R y.2).compContinuousLinearMap
        (ContinuousLinearMap.snd ℝ ℝ Y)) p) =
      ∫ p in T.piece i, φ (T.inv i p) • branchCoordinateDensity (T.inv i) P R p := by
  refine setIntegral_congr_fun (T.measurable i) fun p hp ↦ ?_
  exact branchCoordinateDensity_prod (T.inv i) φ P R p
    (hφ p (T.subset i hp)) (hP p (T.subset i hp))

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
