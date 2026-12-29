module

public import LeanGeometry.Bridges.Kahler.ShrinkerProjectionDensity
public import LeanGeometry.Bridges.Kahler.SmoothVolumeParallel
import LeanGeometry.Bridges.Kahler.ShrinkerHomogeneousBound

/-! # The smooth parallel limit for a homogeneous projection

Connected regular fibers give concavity on every regular ball.
The coordinate growth estimate gives the other input to the horizontal
determinant argument. All limits and tensors refer to the original flow.

A caller may provide the orbit concavity proved by direct image
curvature. The default derives it from the variation on regular fibers.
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

/-- The limit projection is smooth and parallel whenever the given
proper projection has homogeneous holomorphic coordinates and connected
fibers over the regular locus of full measure. -/
theorem IsKahlerRicciShrinker.parallel_limit_of_homogeneous_projection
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
    (rate : Fin m → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
      fderiv ℂ ((i ∘ π) ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
        (rate j : ℂ) * i (π (e.val.symm z)) j)
    (hlog : HasConcaveProjectionDensities hs.positive
      (hs.positive.scalarTransport Φ (a * (n - d : ℕ))) π i d :=
        hs.hasConcaveProjectionDensities_of_regular_fibers hR Φ hγ hπ honto hh hC) :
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
  refine hs.parallel_limit_of_regular_fibers hR Φ hγ σ hπ honto hi hh hregular hC ?_ ?_
  · intro _ e z hz _
    obtain ⟨C, hC₀, h⟩ := hs.homogeneous_differential_bound hR Φ hγ hh rate hRate
      (isCompact_singleton (x := e.val.symm z))
    exact ⟨C, hC₀, h e z hz (mem_singleton _)⟩
  intro _
  have hcard := Fintype.card_congr σ
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  simpa only [show n - d = r by omega] using hlog

end LeanGeometry.Kahler
