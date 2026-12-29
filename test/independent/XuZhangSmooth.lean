module

import LeanGeometry.Bridges.Kahler.SmoothVolumeTrace
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler
open scoped Manifold ContDiff
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {w : ↥(closedForms n X)}
local notation "Vec" => (Fin n → ℂ)
local notation "SmoothR" => C^∞⟮𝓘(ℝ, Vec), X; ℝ⟯

open Matrix MeasureTheory Filter Set
open scoped Topology ComplexOrder
attribute [local instance] realEuclideanModel_manifold
variable [T3Space X] [PreconnectedSpace X] {a : ℝ} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
  {d r m : ℕ} {Y : Type*} [TopologicalSpace Y] {π : X → Y} {i : Y → Fin m → ℂ}

example (hs : IsKahlerRicciShrinker w f a)
    (hRic : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : Vec,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hflow : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (σ : Fin n ≃ Fin d ⊕ Fin r)
    (hproper : IsProperMap π) (honto : Function.Surjective π) (hinc : Continuous i)
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (hfull : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      π ((euclideanChart e).symm y) ∈ regularValues n d π i)
    (hconn : ∀ y ∈ regularValues n d π i, IsPreconnected (π ⁻¹' {y}))
    (hlower : 0 < d → ∀ (e : Chart n X) z, z ∈ e.val.target →
      π (e.val.symm z) ∈ regularValues n d π i → ∃ C > (0 : ℝ), ∀ (v : Vec) (t : ℝ), 0 ≤ t →
        ‖fderiv ℂ ((i ∘ π) ∘ e.val.symm) z v‖ ^ 2 ≤
          C * (star v ⬝ᵥ (rescaledMetricMatrix w Φ a e z t *ᵥ v)).re)
    (hconc : 0 < d → HasConcaveProjectionDensities hs.positive
      (hs.positive.scalarTransport Φ (a * r)) π i d) :
    ∃ (b : ℝ) (G p : SmoothR), (∀ x, p x = G x / a) ∧
      TendstoLocallyUniformly (fun t x ↦ Real.exp (-2 * a * t) * (f (Φ t x) + b)) G atTop ∧
      (∀ x, 0 ≤ G x) ∧ (∀ t x, G (Φ t x) = Real.exp (2 * a * t) * G x) ∧
      (∀ x, hs.positive.gradientSq G x = 2 * a * G x) ∧
      ∀ e : Chart n X,
        (∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
          let z := (euclideanModelEquiv n).symm y
          limUnder atTop (rescaledMetricMatrix w Φ a e z) = metricMatrix (ddC n X p) e z) ∧
        ∀ z ∈ e.val.target,
          let A := metricMatrix w e z
          let P := A⁻¹ * metricMatrix (ddC n X p) e z
          P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
          hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z ∧
          2 * (A⁻¹ * metricMatrix (ddC n X G) e z).trace.re = 2 * a * d ∧
          metricMatrix hs.positive.ricci e z * P = 0 :=
  hs.smooth_limit_of_regular_fibers hRic Φ hflow σ hproper honto hinc hhol hfull hconn hlower hconc

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.smooth_limit_of_regular_fibers
