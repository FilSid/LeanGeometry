module

import LeanGeometry.Bridges.Kahler.HorizontalEuclidean
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix Set Filter Complex
open scoped ContDiff Manifold Topology RealInnerProductSpace

universe u
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
local notation "V(" j ")" => (Fin j → ℂ)
local notation "T" => euclideanModelEquiv n
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

example (hw : IsPositiveForm w)
    (hc : IsCompleteMetric w)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v, 0 ≤ hw.ricci.val e z ![v, I • v])
    (Z : X → V(d))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (p : FunR) (hn : ∀ x, 2 * p x = ∑ i, ‖Z x i‖ ^ 2)
    (hsub : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (Z ∘ e.val.symm) z))
    (hP : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P) (x : X) :
    ∃ L : V(d) → X, Continuous L ∧ IsClosed (range L) ∧ L (Z x) = x ∧
      (∀ t, Z (L t) = t) ∧ (∀ t, 2 * p (L t) = ∑ i, ‖t i‖ ^ 2) ∧
      (∀ (e : Chart n X) t, L t ∈ e.val.source →
        let z := e.val (L t)
        let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
        let D := fderiv ℂ (Z ∘ e.val.symm) z
        let J := fderiv ℂ (e.val ∘ L) t
        ContDiffAt ℂ ω (e.val ∘ L) t ∧ (∀ v, D (J v) = v) ∧
        (∀ v, J (D v) = P *ᵥ v) ∧
        (∀ v b, realMetricPairing (w.val e z) (T (J v)) (T (J b)) =
          ⟪euclideanModelEquiv d v, euclideanModelEquiv d b⟫)) ∧
      ∀ (A : Type u) [NormedAddCommGroup A] [NormedSpace ℝ A] (Ω : Set A),
        IsOpen Ω → IsPreconnected Ω → ∀ γ : A → X, ContinuousOn γ Ω →
        (∀ t ∈ Ω, ∀ e : Chart n X, γ t ∈ e.val.source →
          let z := e.val (γ t)
          let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
          DifferentiableAt ℝ (e.val ∘ γ) t ∧
          ∀ v, P *ᵥ fderiv ℝ (e.val ∘ γ) t v = fderiv ℝ (e.val ∘ γ) t v) →
        ∀ t ∈ Ω, γ t ∈ range L → ∀ b ∈ Ω, γ b ∈ range L :=
  hw.exists_euclidean_horizontal_leaf hc hR Z hh p hn hsub hP x

assert_no_sorry IsPositiveForm.exists_euclidean_horizontal_leaf
