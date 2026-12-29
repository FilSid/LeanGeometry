module

import LeanGeometry.Bridges.Kahler.ShrinkerRegularGeometry
import LeanGeometry.Geometry.Kahler.ParallelCoordinateProjection
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Matrix Filter Set
open scoped Topology Manifold ContDiff

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯

-- Fix the radial subcase. Test the frame expansion *with Pv* on the right,
-- the vertical kernel, and the connection and curvature on the same P.
example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hg : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (π : X → Fin d → ℂ) (hd : d ≤ n) (hp : IsProperMap π) (ho : Function.Surjective π)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (π ∘ e.val.symm) z)
    (hr : regularValues n d π id = univ) (hc : ∀ y, IsPreconnected (π ⁻¹' {y}))
    (rate : Fin d → ℝ)
    (he : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
      fderiv ℂ (π ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
        (rate j : ℂ) * π (e.val.symm z) j)
    (c : ℝ) (hlim : TendstoLocallyUniformly
      (fun t x ↦ Real.exp (-2 * a * t) * (f (Φ t x) + c))
      (fun x ↦ (a / 2) * ∑ j, ‖π x j‖ ^ 2) atTop)
    (hlog : HasConcaveProjectionDensities hs.positive
      (hs.positive.scalarTransport Φ (a * (n - d : ℕ))) π id d) :
    ∃ (G p : FunR) (s r : Fin d → FunR),
      (∀ x, p x = G x / a) ∧ (∀ x, 2 * p x = ∑ j, ‖π x j‖ ^ 2) ∧
      (∀ x i, π x i = (s i x : ℂ) + Complex.I * (r i x : ℂ)) ∧
      ∀ (e : Chart n X) (y : E), S y ∈ e.val.target →
        let W := fun i ↦ hs.positive.chartRealGradient (Sum.elim s r i) e
        let P := fun x (v : E) ↦
          T (((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ S v)
        (∀ i t, chartRealCovDeriv w e (W i) y t = 0) ∧
        (∀ v, P y v = 0 ↔ fderiv ℂ (π ∘ e.val.symm) (S y) (S v) = 0) ∧
        (∀ v, P y v = ∑ i, chartRealMetric w e y (P y v) (W i y) • W i y) ∧
        (∀ u v, chartRealCovDeriv w e (fun x ↦ P x v) y u =
          P y (chartRealConnection w e y u v)) ∧
        (∀ u v z, P y z = z → chartRealCurvature w e y u v z = 0) := by
  obtain ⟨G, p, s, r, hπ, -, hs₁, hr₁, -, -, -, -, -, hpg, -, hnorm, -, hall⟩ :=
    hs.regular_geometry_with_frame_of_radial_limit hR Φ hg hd hp ho hh hr hc rate he hlim hlog
  refine ⟨G, p, s, r, hpg, hnorm, hπ, ?_⟩
  intro e y hy W P
  obtain ⟨hid, -, -, -, -, -, hk, -⟩ := (hall e).2.1 (S y) hy
  have hA := (hall e).2.2 y hy
  refine ⟨?_, ?_, ?_, fun u v ↦ (hA u v 0).1, ?_⟩
  · rintro (i | i) t
    · exact hs₁ i e y hy t
    · exact hr₁ i e y hy t
  · intro v
    exact (T).map_eq_zero_iff.trans (hk (S v))
  · intro v
    have hfix : P y (P y v) = P y v := by
      unfold P
      rw [ContinuousLinearEquiv.symm_apply_apply, mulVec_mulVec, ← pow_two, hid]
    calc
      P y v = P y (P y v) := hfix.symm
      _ = ∑ i, chartRealMetric w e y (W i y) (P y v) • W i y :=
        hs.positive.raised_eq_sum_of_coordinates p s r π hnorm hπ hh e hy (P y v)
      _ = _ := Finset.sum_congr rfl fun i _ ↦ by rw [chartRealMetric_symm w e hy]
  · intro u v z hz
    exact hz ▸ (hA u v z).2

assert_no_sorry eq_of_tendsto_exp_mul_add
assert_no_sorry IsKahlerRicciShrinker.regular_geometry_with_frame_of_radial_limit
assert_no_sorry IsKahlerRicciShrinker.regular_geometry_of_radial_limit
#print axioms LeanGeometry.Kahler.eq_of_tendsto_exp_mul_add
#print axioms LeanGeometry.Kahler.IsKahlerRicciShrinker.regular_geometry_with_frame_of_radial_limit
#print axioms LeanGeometry.Kahler.IsKahlerRicciShrinker.regular_geometry_of_radial_limit
