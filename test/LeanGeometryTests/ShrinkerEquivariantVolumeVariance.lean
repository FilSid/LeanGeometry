module

import LeanGeometry.Bridges.Kahler.EquivariantVolumeVariance
import Mathlib.Util.AssertNoSorry

/-! # Moments and variance of the actual finite rescaled tilt -/

open LeanGeometry.Kahler KAWA MeasureTheory Set
open scoped Manifold ContDiff ENNReal ComplexConjugate

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ x, 0 ≤ hs.positive.scalar x) (b : ℝ)
    (hen : ∀ x, hs.positive.gradientSq f x ≤ 2 * a * (f x + b))
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {s v : ℝ} (hss : 0 ≤ s) (hv : 0 < v) (U Fₛ : FunR) (S : FunC)
    (hU₀ : ∀ x, U x = 2 * Real.exp (-2 * a * s) * (∫ t in 0..s, f (Φ t x) + b))
    (hFₛ : ∀ x, Fₛ x = Real.exp (-2 * a * s) * (f (Φ s x) + b))
    (hS : ∀ x, S x = (Fₛ x : ℂ)) :
    let ε := Real.exp (-2 * a * s)
    let M : FunR := (2 * ε) • (f + ContMDiffMap.const b) + a • U
    let Ω := scaleVolume hs.positive.volume ((-v) • M)
    let μ := hs.positive.measureOfVolume Ω
    IsFiniteMeasure μ ∧ MemLp (S : X → ℂ) 2 μ ∧
      Integrable (fun x ↦ Fₛ x / v) μ ∧ ∀ x, 0 ≤ Fₛ x / v :=
  hs.rescaled_tilt_moments hR b hen Φ hγ hss hv U Fₛ S hU₀ hFₛ hS

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.rescaled_tilt_moments

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ y,
      0 ≤ hs.positive.ricci.val e z ![y,Complex.I • y])
    (b : ℝ) (hen : ∀ x, hs.positive.gradientSq f x ≤ 2 * a * (f x + b))
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    {s v : ℝ} (hss : 0 ≤ s) (hv : 0 < v) (hvs : 2 * v * Real.exp (-2 * a * s) ≤ 1)
    (U Fₛ : FunR) (S : FunC)
    (hU₀ : ∀ x, U x = 2 * Real.exp (-2 * a * s) * (∫ t in 0..s, f (Φ t x) + b))
    (hFₛ : ∀ x, Fₛ x = Real.exp (-2 * a * s) * (f (Φ s x) + b))
    (hS : ∀ x, S x = (Fₛ x : ℂ))
    (ho : let ε := Real.exp (-2 * a * s)
      let M : FunR := (2 * ε) • (f + ContMDiffMap.const b) + a • U
      let Ω := scaleVolume hs.positive.volume ((-v) • M)
      let μ := hs.positive.measureOfVolume Ω
      ∀ g : X → ℂ, MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, ℂ) g → MemLp g 2 μ →
        (∫ x, conj (g x) * (S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)) ∂μ) = 0) :
    let ε := Real.exp (-2 * a * s)
    let M : FunR := (2 * ε) • (f + ContMDiffMap.const b) + a • U
    let Ω := scaleVolume hs.positive.volume ((-v) • M)
    let μ := hs.positive.measureOfVolume Ω
    (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤ ∫ x, Fₛ x / v ∂μ :=
  hs.variance_rescaled_tilt_le_of_orthogonal hR b hen Φ hγ hreg hss hv hvs U Fₛ S hU₀ hFₛ hS ho

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.variance_rescaled_tilt_le_of_orthogonal
