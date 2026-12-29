module

import LeanGeometry.Bridges.Kahler.EquivariantVolumeCurvature
import Mathlib.Util.AssertNoSorry

/-! # Finite shrinker tilt curvature and rotated invariance -/

open LeanGeometry.Kahler KAWA Matrix Set
open scoped Manifold ContDiff ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ y,
      0 ≤ hs.positive.ricci.val e z ![y,Complex.I • y])
    (b : ℝ) (hen : ∀ x, hs.positive.gradientSq f x ≤ 2 * a * (f x + b))
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    (s : ℝ) {v : ℝ} (hv : 0 < v) (hvs : 2 * v * Real.exp (-2 * a * s) ≤ 1)
    (U Fₛ : FunR) (S : FunC)
    (hU₀ : ∀ x, U x = 2 * Real.exp (-2 * a * s) * (∫ t in 0..s, f (Φ t x) + b))
    (hFₛ : ∀ x, Fₛ x = Real.exp (-2 * a * s) * (f (Φ s x) + b))
    (hS : ∀ x, S x = (Fₛ x : ℂ)) :
    let ε := Real.exp (-2 * a * s)
    let M : FunR := (2 * ε) • (f + ContMDiffMap.const b) + a • U
    let Ω := scaleVolume hs.positive.volume ((-v) • M)
    ∀ (e : Chart n X) z, z ∈ e.val.target →
      let R := metricMatrix (ricciVolume Ω) e z
      let Q := hs.positive.chartGradient f e z
      R.PosSemidef ∧
      (∀ y, ‖star (barCoeffs (S ∘ e.val.symm) z) ⬝ᵥ y‖ ^ 2 ≤
        (Fₛ (e.val.symm z) / v) * (star y ⬝ᵥ (R *ᵥ y)).re) ∧
      fderiv ℝ (volumeLogRatio Ω hs.positive.volume ∘ e.val.symm) z (Complex.I • Q) = 0 ∧
      fderiv ℝ (S ∘ e.val.symm) z (Complex.I • Q) = 0 :=
  hs.rescaled_tilt_curvature hR b hen Φ hγ hreg s hv hvs U Fₛ S hU₀ hFₛ hS

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.rescaled_tilt_curvature
