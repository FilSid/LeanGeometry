module

import LeanGeometry.Bridges.Kahler.ShrinkerRegularGeometry
import LeanGeometry.Bridges.Kahler.ShrinkerFibration
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Matrix Filter Set
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯

-- Confirm that all inputs to the radial case are available jointly.
-- This test does not use a product on X, a given projection, or a supplied frame.
example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (d : ℕ) (Φ : Flow ℝ X) (π : X → Fin d → ℂ) (G p : FunR) (s r : Fin d → FunR),
      d ≤ n ∧ (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      IsProperMap π ∧ Function.Surjective π ∧ regularValues n d π id = univ ∧
      (∀ y, IsCompact (π ⁻¹' {y}) ∧ IsConnected (π ⁻¹' {y})) ∧
      (∀ x, p x = G x / a) ∧
      (∃ c : ℝ, TendstoLocallyUniformly
        (fun t x ↦ Real.exp (-2 * a * t) * (f (Φ t x) + c)) G atTop) ∧
      (∀ x i, π x i = (s i x : ℂ) + Complex.I * (r i x : ℂ)) ∧
      (∀ i j x, hs.positive.gradientPair (s i) (s j) x = if i = j then 1 else 0) ∧
      (∀ i j x, hs.positive.gradientPair (r i) (r j) x = if i = j then 1 else 0) ∧
      (∀ i j x, hs.positive.gradientPair (s i) (r j) x = 0) ∧
      ∀ (e : Chart n X) (y : E), S y ∈ e.val.target →
        let A := fun x ↦ (metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)
        let P := fun x (v : E) ↦ T (A x *ᵥ S v)
        (A y) ^ 2 = A y ∧ (A y).trace = (d : ℂ) ∧
        (∀ v, A y *ᵥ v = 0 ↔ fderiv ℂ (π ∘ e.val.symm) (S y) v = 0) ∧
        (∀ i v, chartRealCovDeriv w e (hs.positive.chartRealGradient (Sum.elim s r i) e) y v = 0) ∧
        (∀ v, chartRealCovDeriv w e (hs.positive.chartRealGradient p e) y v = P y v) ∧
        (∀ u v, chartRealCovDeriv w e (fun x ↦ P x v) y u =
          P y (chartRealConnection w e y u v)) ∧
        (∀ u v t, chartRealCurvature w e y u v (P y t) = 0) := by
  obtain ⟨d, Φ, π, hd, hg, hp, ho, -, hh, -, hc, hr, he, -, ⟨c, hlim⟩,
    _, -, -, -, -, -, -, hlog, -⟩ := hs.exists_direct_image_submersion hR
  obtain ⟨G, p, s, r, hπ, -, hs₁, hr₁, hss, hrr, hsr, -, hess, hpg, hG, -, -, hall⟩ :=
    hs.regular_geometry_with_frame_of_radial_limit hR Φ hg hd hp ho hh hr (fun y ↦ (hc y).2.2)
      (fun _ ↦ a) he hlim hlog
  refine ⟨d, Φ, π, G, p, s, r, hd, hg, hp, ho, hr, hc, hpg, ⟨c, ?_⟩, hπ, hss, hrr, hsr, ?_⟩
  · rw [show (G : X → ℝ) = _ from funext hG]
    exact hlim
  intro e y hy A P
  obtain ⟨hid, ht, -, -, -, -, hk, -⟩ := (hall e).2.1 (S y) hy
  have hA := (hall e).2.2 y hy
  refine ⟨hid, ht, hk, ?_, hess e y hy, fun u v ↦ (hA u v 0).1, fun u v t ↦ (hA u v t).2⟩
  rintro (i | i) v
  · exact hs₁ i e y hy v
  · exact hr₁ i e y hy v

assert_no_sorry IsKahlerRicciShrinker.exists_direct_image_submersion
#print axioms LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_direct_image_submersion
