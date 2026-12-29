module

import LeanGeometry.Bridges.Kahler.ProjectionDensityOrbit
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Set MeasureTheory
open Real (exp)
open scoped ContDiff Manifold

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V(" j ")" => (Fin j → ℂ)
local notation "E(" j ")" => EuclideanSpace ℂ (Fin j)

example
    (hw : IsPositiveForm w) (he : hw.ricci + ddC n X f = a • w)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t, z))
    {π : X → V(d)} (hπ : Continuous π) (rate : Fin d → ℝ)
    (heq : ∀ t x, π (Φ t x) = diagonalFlow (fun j ↦ (rate j : ℂ)) t (π x))
    (hn : n = d + r) {m : V(d) → ℝ} (hm : Continuous m) (hp : ∀ y, 0 < m y)
    (hμ : letI : MeasurableSpace X := borel X
          (hw.measureOfVolume hw.volume).map (euclideanModelEquiv d ∘ π) =
            (MeasureTheory.volume : Measure E(d)).withDensity
              (fun y ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm y))))
    (hc : ∀ y, ConcaveOn ℝ (Ici 0) (logDiagonalFlowDensity m rate (2 * a * d) 1 y)) :
    HasConcaveProjectionDensities hw (hw.scalarTransport Φ (a * r)) π id d :=
  hw.hasConcaveProjectionDensities_of_diagonalFlow he Φ hγ hreg hπ rate heq hn hm hp hμ hc

assert_no_sorry IsPositiveForm.hasConcaveProjectionDensities_of_diagonalFlow
