module

import LeanGeometry.Bridges.Kahler.FiberVarianceGlobal
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix MeasureTheory Filter Set
open scoped ContDiff Manifold ComplexOrder ComplexConjugate

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [CompactSpace X] [T2Space X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    (u : FunC) :
    let B (x : X) := ‖hw.fiberLaplacian Ω u x‖ ^ 2 +
      (fiberDivergenceOn Ω (hw.fiberBochnerField Ω u) x).re
    Integrable B (hw.measureOfVolume Ω) ∧
    (∫ x, B x ∂(hw.measureOfVolume Ω)) =
      ∫ x, ‖hw.fiberLaplacian Ω u x‖ ^ 2 ∂(hw.measureOfVolume Ω) :=
  hw.integral_fiberBochner_energy Ω u

variable [PreconnectedSpace X]

example (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    (S : FunC) (R : X → ℝ)
    (hreg : ∀ g : X → ℂ, MemLp g 2 (hw.measureOfVolume Ω) →
      (∀ u, (∫ x, conj (g x) * hw.fiberLaplacian Ω u x ∂(hw.measureOfVolume Ω)) = 0) →
      ∃ u : FunC, g =ᵐ[hw.measureOfVolume Ω] (u : X → ℂ))
    (hR : Integrable R (hw.measureOfVolume Ω)) (hr : ∀ x, 0 ≤ R x)
    (hpos : ∀ x, let e := achart V x
      (metricMatrix (ricciVolume Ω) e (e.val x)).PosSemidef)
    (h : ∀ x, let e := achart V x
      ∀ v : V, ‖star (barCoeffs (S ∘ e.val.symm) (e.val x)) ⬝ᵥ v‖ ^ 2 ≤
        R x * (star v ⬝ᵥ (metricMatrix (ricciVolume Ω) e (e.val x) *ᵥ v)).re) :
    let μ := hw.measureOfVolume Ω
    (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤ ∫ x, R x ∂μ :=
  hw.variance_le_of_curvature_test Ω S R hreg hR hr hpos h

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_fiberBochner_energy
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.variance_le_of_curvature_test
