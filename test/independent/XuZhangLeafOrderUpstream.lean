module

import LeanGeometry.Bridges.Kahler.SmoothVolumeTrace
import LeanGeometry.Bridges.Kahler.HorizontalBackwardFlow
import LeanGeometry.Geometry.Kahler.HorizontalLeaves
import Mathlib.Util.AssertNoSorry

/-! Independent use of the volume input and first Bochner stage, before any base flatness. -/

open LeanGeometry.Kahler KAWA Matrix Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold

variable {n d r m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)}
    {Y : Type*} [TopologicalSpace Y] {π : X → Y} {i : Y → Fin m → ℂ}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "T" => euclideanModelEquiv n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (σ : Fin n ≃ Fin d ⊕ Fin r)
    (hπ : IsProperMap π) (honto : Function.Surjective π) (hi : Continuous i)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (hr : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      π ((euclideanChart e).symm y) ∈ regularValues n d π i)
    (hC : ∀ y ∈ regularValues n d π i, IsPreconnected (π ⁻¹' {y}))
    (hbound : 0 < d → ∀ (e : Chart n X) z, z ∈ e.val.target →
      π (e.val.symm z) ∈ regularValues n d π i → ∃ C > (0 : ℝ), ∀ v t, 0 ≤ t →
        ‖fderiv ℂ ((i ∘ π) ∘ e.val.symm) z v‖ ^ 2 ≤
          C * (star v ⬝ᵥ (rescaledMetricMatrix w Φ a e z t *ᵥ v)).re)
    (hlog : 0 < d →
      HasConcaveProjectionDensities hs.positive (hs.positive.scalarTransport Φ (a * r)) π i d) :
    ∃ (b : ℝ) (G p : FunR) (Ψ : Flow ℝ X),
      TendstoLocallyUniformly (fun t x ↦ Real.exp (-2 * a * t) * (f (Φ t x) + b)) G atTop ∧
      (∀ x, p x = G x / a) ∧
      (∀ (e : Chart n X) (y : E), S y ∈ e.val.target → ∀ v,
        chartRealCovDeriv w e (hs.positive.chartRealGradient p e) y v =
          T (((metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)) *ᵥ S v)) ∧
      (∀ x, hs.positive.IsGradientCurveOn p (fun t ↦ Ψ t x) univ) ∧
      (∀ t x, p (Ψ t x) = Real.exp (2 * t) * p x) ∧
      (∀ x, ∃ y, Tendsto (fun t ↦ Ψ t x) atBot (𝓝 y) ∧ p y = 0) ∧
      ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Ψ t (e.val.symm z) ∈ q.val.source →
        ContDiffAt ℂ 2 (q.val ∘ Ψ t ∘ e.val.symm) z := by
  obtain ⟨b, G, p, hp, hl, -, -, hG, hproj⟩ :=
    hs.smooth_limit_of_regular_fibers hR Φ hγ σ hπ honto hi hh hr hC hbound hlog
  have hP (e : Chart n X) z (hz : z ∈ e.val.target) :
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
        hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z := by
    obtain ⟨hpj, ht, hg, -⟩ := (hproj e).2 z hz
    exact ⟨hpj, ht, hg⟩
  obtain ⟨-, Ψ, -, hψ, hsc, hep, hc⟩ := hs.exists_gradient_flow_of_limit G p hp hG hP
  exact ⟨b, G, p, Ψ, hl, hp, fun e _ hy ↦
    hs.chartRealCovDeriv_eq_projection_of_limit G p hp hG hP e hy,
    hψ, hsc, hep, fun t e q z hz hq ↦ (hc t e q z hz hq).1⟩

assert_no_sorry IsKahlerRicciShrinker.smooth_limit_of_regular_fibers
assert_no_sorry IsKahlerRicciShrinker.chartRealCovDeriv_eq_projection_of_limit
assert_no_sorry IsKahlerRicciShrinker.exists_gradient_flow_of_limit
assert_no_sorry IsPositiveForm.chartRealCovDeriv_horizontal_of_pullback
assert_no_sorry IsPositiveForm.chartRealCovDeriv_kernel_of_mem_closure
#print axioms IsKahlerRicciShrinker.smooth_limit_of_regular_fibers
#print axioms IsKahlerRicciShrinker.chartRealCovDeriv_eq_projection_of_limit
#print axioms IsKahlerRicciShrinker.exists_gradient_flow_of_limit
#print axioms IsPositiveForm.chartRealCovDeriv_horizontal_of_pullback
#print axioms IsPositiveForm.chartRealCovDeriv_kernel_of_mem_closure
