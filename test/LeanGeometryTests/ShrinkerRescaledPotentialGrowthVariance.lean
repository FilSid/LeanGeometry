module

import LeanGeometry.Bridges.Kahler.RescaledPotentialGrowthVariance
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Matrix Filter Set Real MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology Manifold ContDiff ComplexOrder

variable {n : ℕ}
attribute [local instance] realEuclideanModel_manifold
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "μ(" a "," h ")" =>
    riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (b : ℝ) (hen : ∀ x, hs.positive.gradientSq f x ≤ 2 * a * (f x + b))
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    (G : X → ℝ) (hproper : IsProperMap G)
    (hlim : ∀ x, Tendsto (fun s ↦ exp (-2 * a * s) * (f (Φ s x) + b)) atTop (𝓝 (G x)))
    (hn : ∀ x, 0 ≤ G x) (hscale : ∀ t x, G (Φ t x) = exp (2 * a * t) * G x)
    (hratio : ∀ ε : ℝ, 0 < ε → ∃ M, ∀ x, M ≤ f x + b → |G x / (f x + b) - 1| ≤ ε)
    (v : ℝ) (hv : 0 < v) :
    let μ := μ(w,hs.positive)
    v * ((∫ x, exp (-v * G x) ∂μ) * (∫ x, G x ^ 2 * exp (-v * G x) ∂μ) -
      (∫ x, G x * exp (-v * G x) ∂μ) ^ 2) ≤
      (∫ x, exp (-v * G x) ∂μ) * ∫ x, G x * exp (-v * G x) ∂μ :=
  hs.variance_rescaled_limit_le hR b hen Φ hγ hreg G hproper hlim hn hscale hratio v hv

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.variance_rescaled_limit_le
