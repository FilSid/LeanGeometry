module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleFreeDense
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction MeasureTheory Set
open scoped Manifold ContDiff Distributions

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (m + 1) → ℂ)

assert_no_sorry subset_closure_free
assert_no_sorry subset_closure_free_U
assert_no_sorry eqOn_of_eq_on_free
assert_no_sorry liftedOverlap_subset_closure_free

example {k : ℕ} (θ η : 𝓓(C.liftedOverlap D, E [⋀^Fin k]→L[ℝ] ℂ))
    (he : ∀ z ∈ C.liftedOverlap D, orbitStabilizer (C.proj z) = ⊥ → θ z = η z) :
    EqOn θ η (C.liftedOverlap D : Set E) :=
  C.eqOn_of_eq_on_free (C.liftedOverlap D).isOpen (fun _ hz ↦ hz.1)
    θ.contDiff.continuous.continuousOn η.contDiff.continuous.continuousOn he

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
