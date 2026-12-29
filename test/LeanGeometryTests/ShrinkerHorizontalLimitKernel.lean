module

import Mathlib.Util.AssertNoSorry
import LeanGeometry.Bridges.Kahler.HorizontalLimitKernel

open LeanGeometry.Kahler KAWA Matrix Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

variable {n m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w)
    (p : FunR) (e : Chart n X) {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (D : V → V →L[ℂ] F) (hD : ContinuousOn D e.val.target)
    (A : V → ι → M) (l : Filter ι) [l.NeBot]
    (hlim : ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      Tendsto (A (S y)) l (𝓝 (metricMatrix (ddC n X p) e (S y))))
    (hbound : ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤), ∀ v, ∃ C : ℝ, ∀ᶠ t in l,
      ‖D (S y) v‖ ^ 2 ≤ C * (star v ⬝ᵥ (A (S y) t *ᵥ v)).re)
    (hP : ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      let P := (metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)
      P ^ 2 = P) :
    ∀ z ∈ e.val.target, ∀ v,
      D z (((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z) *ᵥ v) = D z v :=
  hw.apply_mulVec_projection_eq_of_ae_tendsto p e D hD A l hlim hbound hP

example [T3Space X] [PreconnectedSpace X] {f : FunR} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {h : X → Fin m → ℂ}
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (h ∘ e.val.symm) z)
    (rate : Fin m → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ i,
      fderiv ℂ (h ∘ e.val.symm) z (hs.positive.chartGradient f e z) i =
        (rate i : ℂ) * h (e.val.symm z) i)
    (p : FunR)
    (hlim : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      limUnder atTop (rescaledMetricMatrix w Φ a e (S y)) = metricMatrix (ddC n X p) e (S y))
    (hP : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P) :
    ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      fderiv ℂ (h ∘ e.val.symm) z
        (((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z) *ᵥ v) =
      fderiv ℂ (h ∘ e.val.symm) z v :=
  hs.homogeneous_differential_mul_projection hR Φ hγ hh rate hRate p hlim hP

example (P : M) (hP : P ^ 2 = P) (D : V →L[ℂ] (Fin m → ℂ))
    (ht : P.trace = (Module.finrank ℂ (LinearMap.range D.toLinearMap) : ℂ))
    (hD : ∀ v, D (P *ᵥ v) = D v) (v : V) :
    P *ᵥ v = 0 ↔ D v = 0 :=
  Matrix.mulVec_eq_zero_iff_of_trace_eq_finrank_range hP D.toLinearMap ht hD v

example (P : M) (hP : P ^ 2 = P) (D : V →L[ℂ] (Fin m → ℂ))
    (honto : Function.Surjective D) (ht : P.trace = (m : ℂ))
    (hD : ∀ v, D (P *ᵥ v) = D v) (v : V) :
    P *ᵥ v = 0 ↔ D v = 0 :=
  Matrix.mulVec_eq_zero_iff_of_trace_eq_finrank hP D.toLinearMap honto
    (by rwa [Module.finrank_pi, Fintype.card_fin]) hD v

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.apply_mulVec_projection_eq_of_ae_tendsto
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.homogeneous_differential_mul_projection
assert_no_sorry Matrix.mulVec_eq_zero_iff_of_trace_eq_finrank_range
assert_no_sorry Matrix.mulVec_eq_zero_iff_of_trace_eq_finrank
