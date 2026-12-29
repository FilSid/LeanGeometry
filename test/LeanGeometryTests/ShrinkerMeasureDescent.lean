module

import LeanGeometry.Bridges.Kahler.ShrinkerMeasureDescent
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Function Filter Set
open scoped Manifold ContDiff
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace V(n) X] [IsManifold I(n) ω X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯}
    {π : X → Y} {i : Y → V(m)}

example (hw : IsPositiveForm w)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hΦ : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source → DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    (hπ : Continuous π) (honto : Surjective π)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (c : Fin m → ℂ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
      fderiv ℂ ((i ∘ π) ∘ e.val.symm) z (hw.chartGradient f e z) j =
        c j * i (π (e.val.symm z)) j)
    (Ψ : Flow ℝ Y) (heq : ∀ t x, π (Φ t x) = Ψ t (π x)) :
    (∀ t y, i (Ψ t y) = diagonalFlow c t (i y)) ∧
      (∀ t y, HasHolomorphicGerm i (Ψ t) y) ∧ ∀ k, IsInvariant Ψ (regularValues n k π i) :=
  hw.homogeneous_base_flow_of_equivariant Φ hγ hΦ hπ honto hh c hRate Ψ heq

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.homogeneous_base_flow_of_equivariant
