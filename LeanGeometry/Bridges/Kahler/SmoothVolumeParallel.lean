module

public import LeanGeometry.Bridges.Kahler.SmoothVolumeTrace
public import LeanGeometry.Geometry.Kahler.HorizontalParallel
import LeanGeometry.Bridges.Kahler.HorizontalBackwardDerivative

/-! # Parallelism of the actual smooth limit projection

The regular fiber estimates furnish one smooth limit potential and a
normalized primitive. The projection of that same primitive is parallel
in the real Levi–Civita connection of the original metric.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter Set MeasureTheory
open Real (exp)
open scoped Topology Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

attribute [local instance] realEuclideanModel_manifold
variable {r m : ℕ} {Y : Type*} [TopologicalSpace Y] {π : X → Y} {i : Y → Fin m → ℂ}
    [T3Space X] [PreconnectedSpace X]

/-- The flow realizing the weak metric limit also determines the smooth
primitive whose projection is parallel in every chart. -/
theorem IsKahlerRicciShrinker.parallel_limit_of_regular_fibers
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (σ : Fin n ≃ Fin d ⊕ Fin r)
    (hπ : IsProperMap π) (honto : Function.Surjective π) (hi : Continuous i)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (hregular : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      π ((euclideanChart e).symm y) ∈ regularValues n d π i)
    (hC : ∀ y ∈ regularValues n d π i, IsPreconnected (π ⁻¹' {y}))
    (hbound : 0 < d → ∀ (e : Chart n X) z, z ∈ e.val.target →
      π (e.val.symm z) ∈ regularValues n d π i → ∃ C > (0 : ℝ), ∀ v t, 0 ≤ t →
        ‖fderiv ℂ ((i ∘ π) ∘ e.val.symm) z v‖ ^ 2 ≤
          C * (star v ⬝ᵥ (rescaledMetricMatrix w Φ a e z t *ᵥ v)).re)
    (hlog : 0 < d →
      HasConcaveProjectionDensities hs.positive (hs.positive.scalarTransport Φ (a * r)) π i d) :
    ∃ (b : ℝ) (G p : FunR), (∀ x, p x = G x / a) ∧
      TendstoLocallyUniformly (fun t x ↦ exp (-2 * a * t) * (f (Φ t x) + b)) G atTop ∧
      (∀ x, 0 ≤ G x) ∧ (∀ t x, G (Φ t x) = exp (2 * a * t) * G x) ∧
      (∀ x, hs.positive.gradientSq G x = 2 * a * G x) ∧
      ∀ e : Chart n X,
        (∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
          let z := (euclideanModelEquiv n).symm y
          limUnder atTop (rescaledMetricMatrix w Φ a e z) = metricMatrix (ddC n X p) e z) ∧
        (∀ z ∈ e.val.target,
          let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
          P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
          hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z ∧
          2 * ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X G) e z).trace.re = 2 * a * d ∧
          metricMatrix hs.positive.ricci e z * P = 0) ∧
        ∀ (y : E), S y ∈ e.val.target → ∀ u v,
          let P := fun x (s : E) ↦
            T (((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ S s)
          chartRealCovDeriv w e (fun x ↦ P x v) y u = P y (chartRealConnection w e y u v) := by
  obtain ⟨b,G,p,hp,hl,hn,hsc,hG,ht⟩ := hs.smooth_limit_of_regular_fibers hR Φ hγ σ
    hπ honto hi hh hregular hC hbound hlog
  refine ⟨b,G,p,hp,hl,hn,hsc,hG,fun e ↦ ⟨(ht e).1, (ht e).2, ?_⟩⟩
  intro y hy u v
  exact hs.positive.chartRealCovDeriv_raised_of_wirtingerBar_eq_zero (ddC n X p) e hy
    (hs.wirtingerBar_projection_eq_zero_of_limit G p hp hG (d := d) (fun q z hz ↦
      ⟨((ht q).2 z hz).1, ((ht q).2 z hz).2.1, ((ht q).2 z hz).2.2.1⟩) e hy) u v

end LeanGeometry.Kahler
