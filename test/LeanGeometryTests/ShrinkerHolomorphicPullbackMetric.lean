module

import LeanGeometry.Geometry.Kahler.HolomorphicPullbackMetric
import LeanGeometry.Geometry.Kahler.CircleReductionMetric
import LeanGeometry.Bridges.Kahler.ShrinkerReductionDensity
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Matrix Complex
open scoped ContDiff Manifold ComplexOrder

section
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)} (hw : IsPositiveForm w) (e : Chart n X)
    (G : (Fin n → ℂ) → (Fin n → ℂ)) {z : Fin n → ℂ}
    (hz : G z ∈ e.val.target) (hi : (fderiv ℂ G z).IsInvertible)
local notation "V" => (Fin n → ℂ)

example :
    let J := LinearMap.toMatrix' (fderiv ℂ G z).toLinearMap
    holomorphicPullbackMatrix w e G z = Jᴴ * metricMatrix w e (G z) * J := rfl

example (u v : V) :
    w.val e (G z) ![fderiv ℂ G z u, fderiv ℂ G z v] =
      2 * (star u ⬝ᵥ (holomorphicPullbackMatrix w e G z *ᵥ v)).im :=
  holomorphicPullbackMatrix_eval w e G hz u v

example (hG : DifferentiableAt ℂ G z) (u v : V) :
    (w.val e (G z)).compContinuousLinearMap (fderiv ℝ G z) ![u,v] =
      2 * (star u ⬝ᵥ (holomorphicPullbackMatrix w e G z *ᵥ v)).im :=
  holomorphicPullbackMatrix_eval_real w e G hz hG u v

example :
    (holomorphicPullbackMatrix w e G z).det =
      (Complex.normSq (LinearMap.toMatrix' (fderiv ℂ G z).toLinearMap).det : ℂ) *
        (metricMatrix w e (G z)).det :=
  det_holomorphicPullbackMatrix w e G z

example : (holomorphicPullbackMatrix w e G z).PosDef :=
  hw.holomorphicPullbackMatrix_posDef e G hz hi

example :
    Real.log (holomorphicPullbackMatrix w e G z).det.re =
      Real.log (metricMatrix w e (G z)).det.re +
        Real.log (Complex.normSq (LinearMap.toMatrix' (fderiv ℂ G z).toLinearMap).det) :=
  hw.log_det_holomorphicPullbackMatrix e G hz hi

-- In the new coordinates the potential acquires the negative Jacobian correction.
include hw hz hi in
example [IsManifold 𝓘(ℂ, V) ω X] (f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯) :
    f (e.val.symm (G z)) - Real.log (holomorphicPullbackMatrix w e G z).det.re =
      reductionPotential w f e (G z) -
        Real.log (Complex.normSq (LinearMap.toMatrix' (fderiv ℂ G z).toLinearMap).det) := by
  rw [hw.log_det_holomorphicPullbackMatrix e G hz hi, ← sub_sub]
  rfl

end

-- Reduction in coordinates that need not be in the chosen atlas.
variable {m : ℕ}
local notation "V" => (Fin m → ℂ)
local notation "W" => (Fin (m + 1) → ℂ)
local notation "η" => (Pi.single 0 1 : W)

example {X : Type*} [TopologicalSpace X] [ChartedSpace W X]
    {w : ↥(closedForms (m + 1) X)} (hw : IsPositiveForm w) (e : Chart (m + 1) X)
    (G : W → W) {z : W} (hz : G z ∈ e.val.target) (hi : (fderiv ℂ G z).IsInvertible)
    (hG : DifferentiableAt ℂ G z) (σ : V →L[ℝ] W) (hσ : ∀ v (i : Fin m), σ v i.succ = v i)
    (ht : ∀ v, (w.val e (G z)).compContinuousLinearMap (fderiv ℝ G z) ![η,σ v] = 0) :
    let S := circleReductionMatrix (holomorphicPullbackMatrix w e G z)
    S.PosDef ∧ ∀ u v, (w.val e (G z)).compContinuousLinearMap (fderiv ℝ G z) ![σ u,σ v] =
      2 * (star u ⬝ᵥ (S *ᵥ v)).im := by
  obtain ⟨hp, he, _⟩ := circleReduction_metric _ _ (hw.holomorphicPullbackMatrix_posDef e G hz hi)
    (holomorphicPullbackMatrix_eval_real w e G hz hG) σ hσ ht
  exact ⟨hp, he⟩

assert_no_sorry LeanGeometry.Kahler.holomorphicPullbackMatrix
assert_no_sorry LeanGeometry.Kahler.holomorphicPullbackMatrix_eval
assert_no_sorry LeanGeometry.Kahler.holomorphicPullbackMatrix_eval_real
assert_no_sorry LeanGeometry.Kahler.det_holomorphicPullbackMatrix
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.holomorphicPullbackMatrix_posDef
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.log_det_holomorphicPullbackMatrix
