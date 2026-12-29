module

import LeanGeometry.Bridges.Kahler.ShrinkerMeasureComponentFlow
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Set Function Topology MeasureTheory
open Real (exp)
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
attribute [local instance] realEuclideanModel_manifold
variable {Y : Type*} [TopologicalSpace Y]

example [MeasurableSpace Y] [BorelSpace Y]
    (Ψ : Flow ℝ Y) (μ : Measure Y) (c : ℝ)
    (h : ∀ t ≥ 0, μ = ENNReal.ofReal (exp (c * t)) • μ.map (Ψ (-t))) (s : ℝ) :
    μ = ENNReal.ofReal (exp (c * s)) • μ.map (Ψ (-s)) :=
  measure_scaling_of_nonnegative_time Ψ μ c h s

assert_no_sorry LeanGeometry.Kahler.measure_scaling_of_nonnegative_time

example
    {n m d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}
    {π : X → Y} {i : Y → V(m)}
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (σ : Fin n ≃ Fin d ⊕ Fin r)
    (hπ : IsProperMap π) (honto : Surjective π) (hi : Continuous i)
    (hcomp : ∀ x, π ⁻¹' {π x} = connectedComponentIn ((i ∘ π) ⁻¹' {i (π x)}) x)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (rate : Fin m → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
      fderiv ℂ ((i ∘ π) ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
        (rate j : ℂ) * i (π (e.val.symm z)) j) :
    letI : MeasurableSpace X := borel X
    letI : MeasurableSpace Y := borel Y
    letI := hs.complete.sigmaCompactSpace
    let S := regularValues n d π i
    let M := riemannianVolumeMeasure (I := realEuclideanModel n) (M := X)
      (realMetricOfPositive w hs.positive)
    let μ := (M.map π).restrict S
    ∃! Ψ : Flow ℝ Y, (∀ t x, π (Φ t x) = Ψ t (π x)) ∧
      (∀ t y, i (Ψ t y) = diagonalFlow (fun j ↦ rate j) t (i y)) ∧
      (∀ t y, HasHolomorphicGerm i (Ψ t) y) ∧ IsInvariant Ψ S ∧
      ∀ s : ℝ, let ρ := fun x ↦ ENNReal.ofReal (hs.positive.scalarTransport Φ (a * r) s x)
        ((M.withDensity ρ).map π).restrict S = μ ∧
        μ = ENNReal.ofReal (exp (-2 * a * d * s)) • μ.map (Ψ (-s)) :=
  hs.existsUnique_component_measure_flow hR Φ hγ σ hπ honto hi hcomp hh rate hRate

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.existsUnique_component_measure_flow
