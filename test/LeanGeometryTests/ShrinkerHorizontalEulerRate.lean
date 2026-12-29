module

import LeanGeometry.Geometry.Kahler.HorizontalEulerRate
import Mathlib.Util.AssertNoSorry

/-! The first Hessian identity fixes the weights of the original
submersion without any radial formula for the limit. -/

open LeanGeometry.Kahler KAWA Filter Matrix
open scoped Manifold ContDiff Topology

example {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {U : E → E} {W : F → F} {f : E → F} {z : E}
    (hf : DifferentiableAt 𝕜 f z) (hD : ContinuousAt (fderiv 𝕜 f) z)
    (hU : DifferentiableAt 𝕜 U z) (hW : DifferentiableAt 𝕜 W (f z)) (h₀ : U z = 0)
    (hrel : ∀ᶠ x in 𝓝 z, fderiv 𝕜 f x (U x) = W (f x)) (v : E) :
    fderiv 𝕜 f z (fderiv 𝕜 U z v) = fderiv 𝕜 W (f z) (fderiv 𝕜 f z v) :=
  fderiv_intertwines_of_eventually_related_of_eq_zero hf hD hU hW h₀ hrel v

assert_no_sorry LeanGeometry.Kahler.fderiv_intertwines_of_eventually_related_of_eq_zero

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V(" j ")" => (Fin j → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

example (hw : IsPositiveForm w) (p : FunR) (Z : X → V(d))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hsub : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (Z ∘ e.val.symm) z))
    (rate : Fin d → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ i,
      fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient p e z) i =
        (rate i : ℂ) * Z (e.val.symm z) i)
    (hD : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      let D := fderiv ℂ (Z ∘ e.val.symm) z
      ∀ v, D (P *ᵥ v) = D v)
    (hHess : ∀ (e : Chart n X) (y : E), S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hw.chartRealGradient p e) y v =
        T (((metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)) *ᵥ S v))
    (hx : ∃ x, p x = 0) (hsq : ∀ x, hw.gradientSq p x = 2 * p x) :
    ∀ i, rate i = 1 :=
  hw.rate_eq_of_projected_gradient p Z hh hsub rate hRate hD hHess hx hsq

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.rate_eq_of_projected_gradient
