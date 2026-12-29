module

import LeanGeometry.Bridges.Kahler.HorizontalIntegralLeaf
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix Filter Set
open scoped Manifold ContDiff Topology
open Real (exp)

universe u
local notation "V(" j ")" => (Fin j → ℂ)
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] [T3Space X] {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

example (hw : IsPositiveForm w)
    (hc : IsCompleteMetric w) (p : FunR) (hp : ∀ x, hw.gradientSq p x = 2 * p x)
    (Ψ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn p (fun t ↦ Ψ t x) univ)
    (hscale : ∀ t x, p (Ψ t x) = exp (2 * t) * p x)
    (hdFlow : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Ψ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Ψ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    {Z : X → V(d)} (hZc : Continuous Z) (hk : IsCompact (Z ⁻¹' {0}))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hsub : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (Z ∘ e.val.symm) z))
    (hZ : ∀ t x, Z (Ψ t x) = exp t • Z x)
    (hker : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z) *ᵥ v = 0 ↔
        fderiv ℂ (Z ∘ e.val.symm) z v = 0) (x : X) :
    ∃ L : V(d) → X, Continuous L ∧ IsClosed (range L) ∧ L (Z x) = x ∧
      (∀ z, Z (L z) = z) ∧ (∀ t z, Ψ t (L z) = L (exp t • z)) ∧
      (∀ (e : Chart n X) t, L t ∈ e.val.source →
        let z := e.val (L t)
        let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
        let D := fderiv ℂ (Z ∘ e.val.symm) z
        let J := fderiv ℂ (e.val ∘ L) t
        ContDiffAt ℂ ω (e.val ∘ L) t ∧ (∀ v, D (J v) = v) ∧
        (∀ v, J (D v) = P *ᵥ v) ∧ (∀ u, P *ᵥ J u = J u) ∧
        ∀ q : Chart n X, L 0 ∈ q.val.source → ∀ u v,
          w.val e z ![J u, J v] =
            w.val q (q.val (L 0)) ![fderiv ℂ (q.val ∘ L) 0 u, fderiv ℂ (q.val ∘ L) 0 v]) ∧
      ∀ (A : Type u) [NormedAddCommGroup A] [NormedSpace ℝ A] (Ω : Set A),
        IsOpen Ω → IsPreconnected Ω → ∀ γ : A → X, ContinuousOn γ Ω →
        (∀ t ∈ Ω, ∀ e : Chart n X, γ t ∈ e.val.source →
          let z := e.val (γ t)
          let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
          DifferentiableAt ℝ (e.val ∘ γ) t ∧
          ∀ v, P *ᵥ fderiv ℝ (e.val ∘ γ) t v = fderiv ℝ (e.val ∘ γ) t v) →
        ∀ t ∈ Ω, γ t ∈ range L → ∀ b ∈ Ω, γ b ∈ range L :=
  hw.exists_flat_leaf_of_gradient_dilations hc p hp Ψ hγ hscale hdFlow hZc hk hh hsub hZ hker x

assert_no_sorry IsPositiveForm.exists_flat_leaf_of_gradient_dilations
