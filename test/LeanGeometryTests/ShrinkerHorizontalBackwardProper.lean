module

import LeanGeometry.Bridges.Kahler.HorizontalBackwardProper
import Mathlib.Util.AssertNoSorry

/-! A proper smooth limit yields one holomorphic submersion with nonempty compact central fiber. -/

open LeanGeometry.Kahler
open KAWA Matrix Filter Set
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example [SimplyConnectedSpace X]
    {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (G p : FunR) {b : ℝ}
    (hlim : TendstoLocallyUniformly
      (fun t x ↦ Real.exp (-2 * a * t) * (f (Φ t x) + b)) G atTop)
    (hp : ∀ x, p x = G x / a)
    (hG : ∀ x, hs.positive.gradientSq G x = 2 * a * G x)
    {d : ℕ} (hP : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
      hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z) :
    d ≤ n ∧ IsProperMap G ∧
    ∃ (s r : Fin d → FunR) (Z : X → (Fin d → ℂ)),
      (∀ x i, Z x i = (s i x : ℂ) + Complex.I * (r i x : ℂ)) ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z) ∧
      (∀ i (e : Chart n X) z, z ∈ e.val.target →
        hs.positive.chartGradient (r i) e z = Complex.I • hs.positive.chartGradient (s i) e z) ∧
      (∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
        chartRealCovDeriv w e (hs.positive.chartRealGradient (s i) e) y v = 0) ∧
      (∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
        chartRealCovDeriv w e (hs.positive.chartRealGradient (r i) e) y v = 0) ∧
      (∀ i j x, hs.positive.gradientPair (s i) (s j) x = if i = j then 1 else 0) ∧
      (∀ i j x, hs.positive.gradientPair (r i) (r j) x = if i = j then 1 else 0) ∧
      (∀ i j x, hs.positive.gradientPair (s i) (r j) x = 0) ∧
      (∀ i (e : Chart n X) z, z ∈ e.val.target →
        fderiv ℂ (Z ∘ e.val.symm) z (hs.positive.chartGradient (s i) e z) = Pi.single i 1) ∧
      (∀ x, 2 * G x = a * ∑ i, ‖Z x i‖ ^ 2) ∧
      ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, Fin d → ℂ) ω Z ∧
      (∀ x, Function.Surjective (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, Fin d → ℂ) Z x)) ∧
      0 ∈ Set.range Z ∧ CompactSpace {x // Z x = 0} :=
  hs.exists_proper_coordinates_of_limit hR Φ hγ G p hlim hp hG hP

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_proper_coordinates_of_limit
