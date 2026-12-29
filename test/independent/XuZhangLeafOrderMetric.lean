module

import LeanGeometry.Bridges.Kahler.HorizontalIntegralLeaf
import LeanGeometry.Geometry.Kahler.EuclideanLeafMetric
import LeanGeometry.Geometry.Kahler.HermitianFlatCoordinates
import Mathlib.Util.AssertNoSorry

/-! Independent test of the entire horizontal leaf prior to using a flat target metric. -/

open LeanGeometry.Kahler KAWA Matrix Set
open scoped Manifold ContDiff RealInnerProductSpace
open Real (exp)

local notation "V(" j ")" => (Fin j → ℂ)
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] [T3Space X] {w : ↥(closedForms n X)}

example (hw : IsPositiveForm w)
    (hc : IsCompleteMetric w) (p : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯)
    (hp : ∀ x, hw.gradientSq p x = 2 * p x)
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
    ∃ (L : V(d) → X) (A : V(d) ≃L[ℂ] V(d)), Continuous L ∧ IsClosed (range L) ∧
      L (Z x) = x ∧ (∀ t, Z (L t) = t) ∧
      (∀ (e : Chart n X) t, L t ∈ e.val.source →
        let z := e.val (L t)
        let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
        let J := fderiv ℂ (e.val ∘ L) t
        ContDiffAt ℂ ω (e.val ∘ L) t ∧
        (∀ u, P *ᵥ J u = J u) ∧
        (∀ u v, w.val e z ![J u, Complex.I • J v] =
          ⟪euclideanModelEquiv d (A u), euclideanModelEquiv d (A v)⟫) ∧
        ∀ u, P *ᵥ u = u → ∃ c : ℝ → V(d), ContDiff ℝ ∞ c ∧ c 0 = t ∧
          HasDerivAt ((e.val ∘ L) ∘ c) u 0 ∧ (∀ s, deriv (deriv c) s = 0)) ∧
      ∀ (Ω : Set ℝ), IsOpen Ω → IsPreconnected Ω → ∀ γ : ℝ → X, ContinuousOn γ Ω →
        (∀ t ∈ Ω, ∀ e : Chart n X, γ t ∈ e.val.source →
          let z := e.val (γ t)
          let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
          DifferentiableAt ℝ (e.val ∘ γ) t ∧
          ∀ v, P *ᵥ fderiv ℝ (e.val ∘ γ) t v = fderiv ℝ (e.val ∘ γ) t v) →
        ∀ t ∈ Ω, γ t ∈ range L → ∀ b ∈ Ω, γ b ∈ range L := by
  obtain ⟨L, hLc, hclosed, hx, hl, -, hj, hmax⟩ :=
    hw.exists_flat_leaf_of_gradient_dilations hc p hp Ψ hγ hscale hdFlow hZc hk hh hsub hZ hker x
  let q := achart V(n) (L 0)
  have hq : L 0 ∈ q.val.source := mem_chart_source _ _
  have hinj : Function.Injective (fderiv ℂ (q.val ∘ L) 0) :=
    (show Function.LeftInverse (fderiv ℂ (Z ∘ q.val.symm) (q.val (L 0)))
      (fderiv ℂ (q.val ∘ L) 0) from (hj q 0 hq).2.1).injective
  obtain ⟨A, hA, -⟩ := hw.exists_euclidean_coordinates q (q.val.map_source hq) _ hinj
  refine ⟨L, A, hLc, hclosed, hx, hl, ?_, hmax ℝ⟩
  intro e t ht z P J
  obtain ⟨ha, -, hproj, hfixed, hmetric⟩ := hj e t ht
  refine ⟨ha, hfixed, ?_, ?_⟩
  · intro u v
    have h := hmetric q hq u (Complex.I • v)
    rw [map_smul, map_smul] at h
    exact h.trans (hA u v)
  intro u hu
  let D := fderiv ℂ (Z ∘ e.val.symm) z
  obtain ⟨c, hc', hc0, hd, he⟩ := exists_contDiff_deriv_eq_const t (D u)
  refine ⟨c, hc', hc0, ?_, he⟩
  have hdc : HasDerivAt c (D u) 0 := by
    rw [← hd 0]
    exact (hc'.differentiable (by simp) _).hasDerivAt
  have hjc : DifferentiableAt ℂ (e.val ∘ L) (c 0) := by
    rw [hc0]
    exact ha.differentiableAt (by simp)
  have hdL := (hjc.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hdc
  rw [hc0] at hdL
  have hv : J (D u) = u := (hproj u).trans hu
  exact hv ▸ (show HasDerivAt ((e.val ∘ L) ∘ c) (J (D u)) 0 from hdL)

assert_no_sorry IsPositiveForm.exists_flat_leaf_of_gradient_dilations
assert_no_sorry IsPositiveForm.exists_euclidean_coordinates
assert_no_sorry exists_contDiff_deriv_eq_const
assert_no_sorry eqOn_add_sub_smul_of_deriv_deriv_eq_zero
#print axioms IsPositiveForm.exists_flat_leaf_of_gradient_dilations
#print axioms IsPositiveForm.exists_euclidean_coordinates
#print axioms exists_contDiff_deriv_eq_const
#print axioms eqOn_add_sub_smul_of_deriv_deriv_eq_zero
