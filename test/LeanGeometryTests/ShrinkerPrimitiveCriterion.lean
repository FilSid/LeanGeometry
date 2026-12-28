module

import LeanGeometry.Bridges.Kahler.PrimitiveCriterion
import Mathlib.Util.AssertNoSorry

/-! # Conditions on regular base balls for volume rigidity -/

open LeanGeometry.Kahler
open KAWA Matrix MeasureTheory Filter Set TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Topology ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n d m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
local notation "V(" k ")" => (Fin k → ℂ)
local notation "μ(" Z "," a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := Z) (realMetricOfPositive a h)

example (w : ↥(closedForms n X)) (Φ : Flow ℝ X) (a : ℝ)
    (π : X → Y) (i : Y → V(m)) (d : ℕ) : Prop :=
  HasPositiveSectionLimits w Φ a π i d

assert_no_sorry LeanGeometry.Kahler.HasPositiveSectionLimits

example {w : ↥(closedForms n X)} (hw : IsPositiveForm w)
    (ρ : ℝ → X → ℝ) (π : X → Y) (i : Y → V(m)) (d : ℕ) : Prop :=
  HasConcaveProjectionDensities hw ρ π i d

assert_no_sorry LeanGeometry.Kahler.HasConcaveProjectionDensities

omit [T2Space X] in
example (w : ↥(closedForms n X)) (Φ : Flow ℝ X) (a : ℝ)
    (hm : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V(n),
      let H (t : ℝ) := Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t)
    {π : X → Y} {i : Y → V(m)}
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (hbound : ∀ (e : Chart n X) z, z ∈ e.val.target →
      π (e.val.symm z) ∈ regularValues n d π i → ∃ C > (0 : ℝ), ∀ v t, 0 ≤ t →
        ‖fderiv ℂ ((i ∘ π) ∘ e.val.symm) z v‖ ^ 2 ≤
          C * (star v ⬝ᵥ (rescaledMetricMatrix w Φ a e z t *ᵥ v)).re) :
    HasPositiveSectionLimits w Φ a π i d :=
  positiveSectionLimits_of_lower_bound w Φ a hm hh hbound

assert_no_sorry LeanGeometry.Kahler.positiveSectionLimits_of_lower_bound
