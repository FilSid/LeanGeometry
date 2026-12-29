module

import LeanGeometry.Bridges.Kahler.ShrinkerLaplace
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "J" => realEuclideanModel n

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ x, 0 ≤ hs.positive.scalar x) (b : ℝ) {u : ℝ} (hu : 0 < u) :
    Integrable (fun x ↦ Real.exp (-u * (f x + b)))
      (riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hs.positive)) ∧
    Integrable (fun x ↦ (f x + b) * Real.exp (-u * (f x + b)))
      (riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hs.positive)) :=
  hs.integrable_exp_neg_mul_add hR b hu

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.integrable_exp_neg_mul_add

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ x, 0 ≤ hs.positive.scalar x) (b : ℝ) {u : ℝ} (hu : 0 < u) :
    Integrable (fun x ↦ Real.exp (-u * (f x + b))) (hs.positive.measureOfVolume hs.positive.volume) ∧
    Integrable (fun x ↦ (f x + b) * Real.exp (-u * (f x + b)))
      (hs.positive.measureOfVolume hs.positive.volume) :=
  hs.integrable_exp_neg_mul_add_measureOfVolume hR b hu

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.integrable_exp_neg_mul_add_measureOfVolume
