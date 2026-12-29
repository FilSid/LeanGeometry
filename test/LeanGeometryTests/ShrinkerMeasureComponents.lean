module

import LeanGeometry.Bridges.Kahler.ShrinkerMeasureComponents
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Set Function Topology
open scoped Manifold ContDiff
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y}

example {Z : Type*}
    (Φ : Flow ℝ X) (hπ : IsQuotientMap π) (H : X → Z)
    (hcomp : ∀ x, π ⁻¹' {π x} = connectedComponentIn (H ⁻¹' {H x}) x)
    (hH : ∀ t x y, H x = H y → H (Φ t x) = H (Φ t y)) :
    ∃! Ψ : Flow ℝ Y, ∀ t x, π (Φ t x) = Ψ t (π x) :=
  existsUnique_flow_of_level_components Φ hπ H hcomp hH

assert_no_sorry LeanGeometry.Kahler.existsUnique_flow_of_level_components

example
    {n m : ℕ} [ChartedSpace V(n) X] [IsManifold I(n) ω X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯}
    (hw : IsPositiveForm w)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hΦ : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source → DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    (hπ : IsQuotientMap π) {i : Y → V(m)}
    (hcomp : ∀ x, π ⁻¹' {π x} = connectedComponentIn ((i ∘ π) ⁻¹' {i (π x)}) x)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (c : Fin m → ℂ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
      fderiv ℂ ((i ∘ π) ∘ e.val.symm) z (hw.chartGradient f e z) j =
        c j * i (π (e.val.symm z)) j) :
    ∃! Ψ : Flow ℝ Y, (∀ t x, π (Φ t x) = Ψ t (π x)) ∧
      (∀ t y, i (Ψ t y) = diagonalFlow c t (i y)) ∧
      (∀ t y, HasHolomorphicGerm i (Ψ t) y) ∧ ∀ k, IsInvariant Ψ (regularValues n k π i) :=
  hw.existsUnique_homogeneous_component_flow Φ hγ hΦ hπ hcomp hh c hRate

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.existsUnique_homogeneous_component_flow
