module

import LeanGeometry.Bridges.Kahler.HorizontalFlatPotential
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix Set
open Complex (I)
open scoped Manifold ContDiff RealInnerProductSpace

local notation "V(" j ")" => (Fin j → ℂ)
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] [T3Space X] {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯
local notation "B" => euclideanModelEquiv d

example (hw : IsPositiveForm w)
    (hc : IsCompleteMetric w) (p : FunR) (hp : ∀ x, hw.gradientSq p x = 2 * p x)
    (Ψ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn p (fun t ↦ Ψ t x) univ)
    (hscale : ∀ t x, p (Ψ t x) = Real.exp (2 * t) * p x)
    (hdFlow : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Ψ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Ψ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    {Z : X → V(d)} (hZc : Continuous Z) (hk : IsCompact (Z ⁻¹' {0}))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hsub : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (Z ∘ e.val.symm) z))
    (hZ : ∀ t x, Z (Ψ t x) = Real.exp t • Z x)
    (hker : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z) *ᵥ v = 0 ↔
        fderiv ℂ (Z ∘ e.val.symm) z v = 0)
    (hg : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let Q := hw.chartGradient p e z
      ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z) *ᵥ Q = Q ∧
      fderiv ℂ (Z ∘ e.val.symm) z Q = Z (e.val.symm z))
    (H : V(d) → ℝ) (hH : ContDiff ℝ ∞ H) (hf : ∀ x, p x = H (Z x)) (x : X) :
    ∃ A : V(d) ≃L[ℂ] V(d),
      (∀ z u v, localDDC H z ![u, I • v] = ⟪B (A u), B (A v)⟫) ∧
      (∀ z, 2 * H z = ∑ i, ‖A z i‖ ^ 2) ∧
      ∃ L : V(d) → X, Continuous L ∧ IsClosed (range L) ∧ L (Z x) = x ∧
        (∀ t, Z (L t) = t) ∧ ∀ (e : Chart n X) t, L t ∈ e.val.source →
          let z := e.val (L t)
          let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
          let D := fderiv ℂ (Z ∘ e.val.symm) z
          let J := fderiv ℂ (e.val ∘ L) t
          ContDiffAt ℂ ω (e.val ∘ L) t ∧ (∀ v, D (J v) = v) ∧
          (∀ v, J (D v) = P *ᵥ v) ∧ (∀ u, P *ᵥ J u = J u) ∧
          ∀ u v, w.val e z ![J u, I • J v] = ⟪B (A u), B (A v)⟫ :=
  hw.exists_flat_base_of_gradient_dilations hc p hp Ψ hγ hscale hdFlow hZc hk hh hsub hZ hker hg H hH hf x

assert_no_sorry IsPositiveForm.exists_flat_base_of_gradient_dilations
