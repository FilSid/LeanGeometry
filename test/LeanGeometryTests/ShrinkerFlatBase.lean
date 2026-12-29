module

import LeanGeometry.Bridges.Kahler.ShrinkerFlatBase
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix Filter Set MeasureTheory
open Complex (I)
open Real (exp)
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise

local notation "V(" j ")" => (Fin j → ℂ)
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] [T3Space X] [PreconnectedSpace X]
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "B" => euclideanModelEquiv d
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "T" => euclideanModelEquiv n
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

variable {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

example
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {Z : X → V(d)} (hZ : IsProperMap Z) (ho : Function.Surjective Z)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hsub : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (Z ∘ e.val.symm) z))
    (hC : ∀ y, IsPreconnected (Z ⁻¹' {y}))
    (rate : Fin d → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
      fderiv ℂ (Z ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
        (rate j : ℂ) * Z (e.val.symm z) j)
    {p G : FunR} {b : ℝ} (hp : ∀ x, p x = G x / a)
    (hl : TendstoLocallyUniformly (fun t x ↦ exp (-2 * a * t) * (f (Φ t x) + b)) G atTop)
    (hG : ∀ x, hs.positive.gradientSq G x = 2 * a * G x)
    (hlim : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      limUnder atTop (rescaledMetricMatrix w Φ a e (S y)) = metricMatrix (ddC n X p) e (S y))
    (hP : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
      hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z) :
    ∃ H : V(d) → ℝ, ContDiff ℝ ∞ H ∧ (∀ x, p x = H (Z x)) ∧
    (∀ q v, v ≠ 0 → 0 < localDDC H q ![v, I • v]) ∧
    (∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      let D := fderiv ℂ (Z ∘ e.val.symm) z
      (∀ v, P *ᵥ v = 0 ↔ D v = 0) ∧ BijOn D (range P.mulVec) univ ∧
      ∀ u v, P *ᵥ u = u →
        w.val e z ![u, I • v] = localDDC H (Z (e.val.symm z)) ![D u, I • D v]) ∧
    (∀ (e : Chart n X) (y : E), S y ∈ e.val.target →
      ∀ {U W : E → E}, DifferentiableAt ℝ U y → DifferentiableAt ℝ W y →
      (∀ᶠ x in 𝓝 y, ((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ
        S (U x) = S (U x)) →
      (∀ᶠ x in 𝓝 y, ((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ
        S (W x) = S (W x)) →
      let P := (metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)
      let L := fderiv ℝ W y (U y) - fderiv ℝ U y (W y)
      let D := chartRealCovDeriv w e W y (U y)
      P *ᵥ S L = S L ∧ P *ᵥ S D = S D) ∧
    (∀ (e : Chart n X) (y : E), S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hs.positive.chartRealGradient p e) y v =
        T (((metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)) *ᵥ S v)) ∧
    (∀ i, rate i = a) ∧
    ∃ A : V(d) ≃L[ℂ] V(d),
      (∀ z u v, localDDC H z ![u, I • v] = ⟪B (A u), B (A v)⟫) ∧
      ∀ z, 2 * H z = ∑ i, ‖A z i‖ ^ 2 :=
  hs.exists_flat_base_of_smooth_limit hR Φ hγ hZ ho hh hsub hC rate hRate hp hl hG hlim hP

assert_no_sorry IsKahlerRicciShrinker.exists_flat_base_of_smooth_limit
