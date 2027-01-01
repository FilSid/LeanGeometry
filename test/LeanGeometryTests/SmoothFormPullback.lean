module

import LeanGeometry.Analysis.SmoothFormPullback
import LeanGeometry.Bridges.Kahler.ShrinkerCircleTestPullback
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction Set
open scoped Manifold ContDiff

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (m + 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

example {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ}
    (P : Q → Y) (R : Y → Y [⋀^Fin k]→L[ℝ] ℂ)
    (hP : ContDiffOn ℝ ∞ (P ∘ C.proj) (C.liftedOverlap D : Set E))
    (hR : ∀ b ∈ C.V ∩ D.V, ContDiffAt ℝ ∞ R (P b)) :
    ContDiffOn ℝ ∞ (fun z ↦ (R (P (C.proj z))).compContinuousLinearMap
      (fderiv ℝ (P ∘ C.proj) z)) (C.liftedOverlap D : Set E) := by
  refine contDiffOn_formPullback (R := R) (C.liftedOverlap D).isOpen hP ?_
  rintro _ ⟨z, hz, rfl⟩
  apply hR (C.proj z)
  refine ⟨?_, hz.2⟩
  rw [← C.image_proj]
  exact mem_image_of_mem C.proj hz.1

assert_no_sorry LeanGeometry.contDiffOn_formPullback

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
