module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleWeightedLift
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleAmbientForm

/-! # Weighted lifts as pullbacks from a product -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Set KAWA MulAction
open scoped Manifold ContDiff Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)
    {k : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

local notation "E" => (Fin (m + 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

/-- Adjoining the weight to the ambient map expresses the weighted lift
as the pullback of a form on the product. -/
theorem weightedLift_ambientPullback_eq (φ : Q → ℝ) (P : Q → Y)
    (R : Y → Y [⋀^Fin k]→L[ℝ] ℂ) (z : E) (hz : z ∈ C.U)
    (hφ : DifferentiableAt ℝ (φ ∘ C.proj) z) (hP : DifferentiableAt ℝ (P ∘ C.proj) z) :
    C.weightedLift φ (C.ambientPullback P R) z =
      C.ambientPullback (fun q ↦ (φ q, P q))
        (fun y : ℝ × Y ↦ y.1 • (R y.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ Y)) z := by
  have hd : fderiv ℝ ((fun q ↦ (φ q, P q)) ∘ C.proj) z =
      (fderiv ℝ (φ ∘ C.proj) z).prod (fderiv ℝ (P ∘ C.proj) z) := hφ.fderiv_prodMk hP
  rw [C.weightedLift_apply φ _ hz]
  unfold ambientPullback
  rw [hd]
  rfl

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
