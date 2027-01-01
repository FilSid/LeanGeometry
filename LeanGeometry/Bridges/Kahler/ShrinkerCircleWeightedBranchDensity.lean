module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchCoordinate
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Weights in ordinary branch coordinates -/

public section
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

/-- Projecting to the second factor in each argument of the form leaves
only the value of the weight in the branch density. -/
theorem branchCoordinateDensity_prod (ι : V → Q) (φ : Q → ℝ) (P : Q → Y)
    (R : Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ) (p : V)
    (hφ : DifferentiableAt ℝ (φ ∘ ι) p) (hP : DifferentiableAt ℝ (P ∘ ι) p) :
    branchCoordinateDensity ι (fun q ↦ (φ q, P q))
      (fun y : ℝ × Y ↦ y.1 • (R y.2).compContinuousLinearMap
        (ContinuousLinearMap.snd ℝ ℝ Y)) p =
      φ (ι p) • branchCoordinateDensity ι P R p := by
  have hd : fderiv ℝ ((fun q ↦ (φ q, P q)) ∘ ι) p =
      (fderiv ℝ (φ ∘ ι) p).prod (fderiv ℝ (P ∘ ι) p) := hφ.fderiv_prodMk hP
  rw [branchCoordinateDensity, hd]
  rfl

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
