module

public import LeanGeometry.Bridges.Kahler.HorizontalIntegralLeaf
public import LeanGeometry.Geometry.Kahler.HorizontalFlatBase

/-! # Quadratic potential and flat metric on the base

Suppose a normalized gradient dilates the values of a holomorphic
submersion. Assume only a smooth descent of the potential, with no
prescribed metric on the base. Construct the maximal integral leaf
through an arbitrary point and use its induced metric to normalize
the coordinates. Thus the *same* complex-linear equivalence works for
both the Levi form and the potential. No parallelism is required.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Set
open Complex (I)
open scoped Manifold ContDiff RealInnerProductSpace

local notation "V(" j ")" => (Fin j → ℂ)
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] [T3Space X] {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯
local notation "B" => euclideanModelEquiv d

/-- The induced metric of a maximal integral leaf gives a flat coordinate
system for the descended Levi form. The center fiber alone needs to be
compact. The ambient manifold need not be a soliton. -/
theorem IsPositiveForm.exists_flat_base_of_gradient_dilations (hw : IsPositiveForm w)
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
          ∀ u v, w.val e z ![J u, I • J v] = ⟪B (A u), B (A v)⟫ := by
  obtain ⟨L, hLc, hcl, hx, hL, -, ht, -⟩ :=
    IsPositiveForm.exists_flat_leaf_of_gradient_dilations.{0,_} hw hc p hp Ψ hγ hscale hdFlow hZc hk hh hsub hZ hker x
  obtain ⟨A, hA, hnorm⟩ :=
    hw.exists_flat_coordinates_of_horizontal_section Z hh p H hH hf L hL (by
      intro e t he
      obtain ⟨-, h₁, -, h₂, h₃⟩ := ht e t he
      exact ⟨h₁, h₂, h₃⟩)
  refine ⟨A, hA, ?_, L, hLc, hcl, hx, hL, ?_⟩
  · intro z
    have h := hw.two_mul_eq_norm_sq_of_horizontal_gradient Z hh p H hH hf hp hg A hnorm (L z)
    rwa [hf, hL] at h
  · intro e t he z P D J
    obtain ⟨ha, hd, hj, ht', -⟩ := ht e t he
    refine ⟨ha, hd, hj, ht', fun u v ↦ ?_⟩
    have h := hw.pairing_eq_levi_of_horizontal Z hh p H hH hf e (e.val.map_source he)
      (J u) (J v) (ht' u)
    dsimp only at h
    rw [h, hA, hd, hd]

end LeanGeometry.Kahler
