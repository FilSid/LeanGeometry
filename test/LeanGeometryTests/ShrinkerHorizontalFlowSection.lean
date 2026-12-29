module

import LeanGeometry.Bridges.Kahler.HorizontalFlowSection
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix Filter Set
open scoped Manifold ContDiff Topology
open Real (exp)

local notation "V(" j ")" => (Fin j → ℂ)
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] [T3Space X] {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

example (hw : IsPositiveForm w)
    (hc : IsCompleteMetric w) (p : FunR) (hp : ∀ x, hw.gradientSq p x = 2 * p x)
    (Ψ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn p (fun t ↦ Ψ t x) univ)
    (hscale : ∀ t x, p (Ψ t x) = exp (2 * t) * p x)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Ψ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Ψ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    {Z : X → V(d)} (hZc : Continuous Z) (hk : IsCompact (Z ⁻¹' {0}))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hsub : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (Z ∘ e.val.symm) z))
    (hZ : ∀ t x, Z (Ψ t x) = exp t • Z x) :
    ∃ R : X → X, Continuous R ∧ (∀ x, Z (R x) = 0) ∧
      (∀ x, Z x = 0 → R x = x) ∧
      (∀ (e q : Chart n X) z, z ∈ e.val.target → R (e.val.symm z) ∈ q.val.source →
        ContDiffAt ℂ ω (q.val ∘ R ∘ e.val.symm) z ∧
        ∀ v, fderiv ℂ (q.val ∘ R ∘ e.val.symm) z v = 0 ↔
          ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z) *ᵥ v = v) ∧
      ∀ x, ∃ L : V(d) → X, Continuous L ∧ (∀ z, Z (L z) = z) ∧
        (∀ y, R y = R x ↔ L (Z y) = y) ∧
        (∀ (e : Chart n X) z, L z ∈ e.val.source → ContDiffAt ℂ ω (e.val ∘ L) z) ∧
        ∀ t z, Ψ t (L z) = L (exp t • z) :=
  hw.exists_section_of_gradient_dilations hc p hp Ψ hγ hscale hd hZc hk hh hsub hZ

assert_no_sorry IsPositiveForm.exists_section_of_gradient_dilations
