module

import LeanGeometry.Geometry.Kahler.ScalarConcavity
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Set MeasureTheory Function
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
local notation "V" => (Fin n → ℂ)

example (hs : IsKahlerRicciShrinker w f a)
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (b : ℝ) (μ : Measure Z) [IsFiniteMeasure μ] [NeZero μ] {i : Z → X} (hi : Continuous i)
    (hv : ∀ t > 0, let ρ := hs.positive.scalarTransport Φ b t ∘ i
      let S := fun z ↦ hs.positive.scalar (Φ t (i z)) - b
      let R := fun z ↦
        let x := Φ t (i z)
        let e := achart V x
        let Q := hs.positive.chartGradient f e (e.val x)
        hs.positive.ricci.val e (e.val x) ![Q,Complex.I • Q]
      let m := (∫ z, S z * ρ z ∂μ) / (∫ z, ρ z ∂μ)
      2 * (∫ z, (S z - m) ^ 2 * ρ z ∂μ) ≤ ∫ z, R z * ρ z ∂μ) :
    ConcaveOn ℝ (Ici 0) (fun t ↦ Real.log (∫ z, hs.positive.scalarTransport Φ b t (i z) ∂μ)) := by
  exact hs.concaveOn_log_scalarTransport Φ hγ b μ hi hv

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.concaveOn_log_scalarTransport
