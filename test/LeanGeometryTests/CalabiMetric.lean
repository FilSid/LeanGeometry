module

import LeanGeometry.KahlerRicciFlow.CalabiMetric
import Mathlib.Util.AssertNoSorry

open KAWA Matrix Complex Set
open scoped ContDiff Manifold Matrix.Norms.Elementwise

assert_no_sorry KAWA.wirtingerBar_wirtinger_chernFrame_metric
assert_no_sorry KAWA.sum_frame_hessian_chernFrame_metric

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {g : ↥(closedForms n X)} {z : Fin n → ℂ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

example (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target) (k l : Fin n) :
    let J := chernFrame (metricMatrix g e) z
    let H := fun y ↦ (J y)ᴴ * metricMatrix g e y * J y
    wirtingerBar (fun y ↦ wirtinger H y (Pi.single k 1)) z (Pi.single l 1) =
      -loweredCurvature g e z k l :=
  wirtingerBar_wirtinger_chernFrame_metric hg e hz k l

example (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target)
    {P : Mat} (hP : (metricMatrix g e z)⁻¹ = P * Pᴴ) :
    let J := chernFrame (metricMatrix g e) z
    let H := fun y ↦ (J y)ᴴ * metricMatrix g e y * J y
    let D := fderiv ℝ (fderiv ℝ H) z
    (∑ a : Fin n, (4 : ℝ)⁻¹ •
      (D (fun i ↦ P i a) (fun i ↦ P i a) +
       D (I • (fun i ↦ P i a)) (I • (fun i ↦ P i a)))) =
       -metricMatrix (ricciForm g hg) e z :=
  sum_frame_hessian_chernFrame_metric hg e hz hP

-- The spatial contraction is the time derivative of the actual metric.
example {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {t T : ℝ}
    (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ico 0 T)
    (hg : IsKahler (w t)) (e : Chart n X) (hz : z ∈ e.val.target)
    {P : Mat} (hP : (metricMatrix (w t) e z)⁻¹ = P * Pᴴ) :
    let J := chernFrame (metricMatrix (w t) e) z
    let H := fun y ↦ (J y)ᴴ * metricMatrix (w t) e y * J y
    let D := fderiv ℝ (fderiv ℝ H) z
    HasDerivWithinAt (fun s ↦ metricMatrix (w s) e z)
      (∑ a : Fin n, (4 : ℝ)⁻¹ •
        (D (fun i ↦ P i a) (fun i ↦ P i a) +
         D (I • (fun i ↦ P i a)) (I • (fun i ↦ P i a)))) (Ico 0 T) t := by
  intro J H D
  rw [sum_frame_hessian_chernFrame_metric hg e hz hP]
  exact hw.hasDerivWithinAt_metricMatrix ht hg e hz
