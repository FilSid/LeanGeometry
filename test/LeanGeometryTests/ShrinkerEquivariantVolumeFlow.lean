module

import LeanGeometry.Bridges.Kahler.EquivariantVolumeFlow
import Mathlib.Util.AssertNoSorry

/-! # The normalizing coefficient in the finite rescaled volume identity -/

open LeanGeometry.Kahler KAWA MeasureTheory Set
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "μ(" a "," h ")" =>
    riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive a h)
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ y,
      0 ≤ hs.positive.ricci.val e z ![y,Complex.I • y])
    (b : ℝ) (hen : ∀ x, hs.positive.gradientSq f x ≤ 2 * a * (f x + b))
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    {u v s : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (hss : 0 ≤ s) :
    let ε := Real.exp (-2 * a * s)
    let c := u + v * ε
    let F (x : X) := f x + b
    let ρ (x : X) :=
      let e := achart V x
      let z := e.val x
      let W := metricMatrix w e z
      let B := rescaledMetricMatrix w Φ a e z s
      Real.exp (-(u * F x + v * (ε * F (Φ s x)))) * (u • W + v • B).det.re / W.det.re
    Integrable ρ μ(w,hs.positive) ∧
      (∫ x, ρ x ∂μ(w,hs.positive)) = c ^ n * (∫ x, Real.exp (-c * F x) ∂μ(w,hs.positive)) ∧
      ∀ x, 0 ≤ ρ x ∧ ρ x ≤ (u + v) ^ n * Real.exp (-u * F x) :=
  hs.integral_tilted_rescaled_volume hR b hen Φ hγ hreg hu hv hss

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.integral_tilted_rescaled_volume

example (hw : IsPositiveForm w) (Φ : Flow ℝ X)
    (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ) (b : ℝ)
    (hen : ∀ x, hw.gradientSq f x ≤ 2 * a * (f x + b)) (x : X) :
    Antitone (fun t : ℝ ↦ Real.exp (-2 * a * t) * (f (Φ t x) + b)) :=
  IsKahlerRicciShrinker.antitone_rescaled_of_speed hw Φ hγ b hen x

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.antitone_rescaled_of_speed
