module

public import LeanGeometry.Bridges.Kahler.PrimitiveRestriction
public import LeanGeometry.Geometry.Kahler.PrimitiveHorizontal

/-! # The horizontal form of the weak limit on a product chart

Compare the original chart with a holomorphic section after projecting
to the base. Equality of the potentials identifies the limiting tensor
almost everywhere, including its mixed and vertical blocks. The section
also gives a representative of the base Hessian in every line test.
-/

public section
namespace LeanGeometry.Kahler

open Filter MeasureTheory TopologicalSpace Set KAWA Matrix Complex
open scoped Distributions Topology Manifold ContDiff ComplexOrder

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V(" k ")" => (Fin k → ℂ)
local notation "E(" k ")" => EuclideanSpace ℂ (Fin k)

/-- On a product chart where the potential descends to the base, its
limiting matrix is the pullback of a positive semidefinite base matrix
almost everywhere. The latter is the weak Hessian of the base potential. -/
theorem ae_horizontal_of_eqOn (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    {a : ℝ} (ha : 0 < a) {U : ℝ → X → ℝ} {g : X → ℝ}
    (hU : TendstoLocallyUniformly U g atTop)
    (hd : ∀ (s : ℝ) (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℝ 2 (U s ∘ e.val.symm) z ∧ ∀ u v,
        Real.exp (-2 * a * s) * pullbackPairing w (Φ s) e z u v =
          Real.exp (-2 * a * s) * w.val e z ![u,v] + localDDC (U s ∘ e.val.symm) z ![u,v])
    (hm : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V(n),
      let H (t : ℝ) := Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (D : Opens E(n)) (B : Opens E(d))
    (e q : Chart n X) (P : V(n) → V(n)) (S : V(d) → V(n)) (b : E(d) → ℝ)
    (hP : ∀ y ∈ D, P ((euclideanModelEquiv n).symm y) ∈ e.val.target ∧
      ContDiffAt ℂ 2 P ((euclideanModelEquiv n).symm y))
    (hS : ∀ x ∈ B, S ((euclideanModelEquiv d).symm x) ∈ q.val.target ∧
      ContDiffAt ℂ 2 S ((euclideanModelEquiv d).symm x))
    (hb : ∀ x ∈ B, g (q.val.symm (S ((euclideanModelEquiv d).symm x))) = b x)
    (he : ∀ y ∈ D, let z := (euclideanModelEquiv n).symm y
      let x := euclideanModelEquiv d (horizontalProjection σ z)
      x ∈ B ∧ g (e.val.symm (P z)) = b x) :
    let A e z := limUnder atTop (rescaledMetricMatrix w Φ a e z)
    let β := fun x : E(d) ↦
      let u := (euclideanModelEquiv d).symm x
      let J := LinearMap.toMatrix' (fderiv ℂ S u).toLinearMap
      Jᴴ * A q (S u) * J
    (∀ x ∈ B, (β x).PosSemidef) ∧
    (∀ v : V(d), let L := fun x ↦ 2 * (star v ⬝ᵥ (β x *ᵥ v)).re
      LocallyIntegrableOn L B volume ∧ ∀ η : 𝓓(B, ℝ),
        (∫ x, weakLevi η (euclideanModelEquiv d v) x * b x) = ∫ x, η x * L x) ∧
    ∀ᵐ y ∂volume.restrict D, let z := (euclideanModelEquiv n).symm y
      let x := euclideanModelEquiv d (horizontalProjection σ z)
      let J := LinearMap.toMatrix' (fderiv ℂ P z).toLinearMap
      (Jᴴ * A e (P z) * J).submatrix σ.symm σ.symm = fromBlocks (β x) 0 0 0 := by
  intro A β
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have hz := (hS x hx).1
    exact (tendsto_rescaledMetricMatrix w Φ a q hz (hm q _ hz)).2.1.conjTranspose_mul_mul_same _
  · intro v L
    obtain ⟨hi,ht⟩ := weakLevi_limit_comp_holomorphic w Φ ha hU q
      (fun s ↦ hd s q) (hm q) B S hS v
    have hL : L = fun x ↦ let u := (euclideanModelEquiv d).symm x
        let w' := fderiv ℂ S u v
        2 * (star w' ⬝ᵥ (A q (S u) *ᵥ w')).re := by
      funext x
      let u := (euclideanModelEquiv d).symm x
      let J := LinearMap.toMatrix' (fderiv ℂ S u).toLinearMap
      have hJ : J *ᵥ v = fderiv ℂ S u v := LinearMap.toMatrix'_mulVec _ v
      change 2 * (star v ⬝ᵥ ((Jᴴ * A q (S u) * J) *ᵥ v)).re = _
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star v) Jᴴ, ← star_mulVec, hJ]
    rw [hL]
    refine ⟨hi,fun η ↦ ?_⟩
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)) (ht η)
    dsimp only
    by_cases hx : x ∈ B
    · rw [hb x hx]
    rw [weakLevi_test_zero_of_notMem η _ hx,zero_mul,zero_mul]
  let p := horizontalProjection σ
  let Z := (euclideanModelEquiv n).symm
  have hs (y : E(n)) (hy : y ∈ D) :
      S (p (Z y)) ∈ q.val.target ∧ ContDiffAt ℂ 2 S (p (Z y)) := by
    have h := hS _ (he y hy).1
    rw [(euclideanModelEquiv d).symm_apply_apply] at h
    exact h
  have hR (y : E(n)) (hy : y ∈ D) :
      (S ∘ p) (Z y) ∈ q.val.target ∧ ContDiffAt ℂ 2 (S ∘ p) (Z y) :=
    ⟨(hs y hy).1,(hs y hy).2.comp (Z y) p.contDiff.contDiffAt⟩
  have hEq (y : E(n)) (hy : y ∈ D) : g (e.val.symm (P (Z y))) =
      g (q.val.symm ((S ∘ p) (Z y))) := by
    have h := hb _ (he y hy).1
    rw [(euclideanModelEquiv d).symm_apply_apply] at h
    exact (he y hy).2.trans h.symm
  have ht := ae_eq_pullbacks_of_eqOn w Φ ha hU hd hm D e q P (S ∘ p) hP hR hEq
  filter_upwards [ht,ae_restrict_mem D.isOpen.measurableSet] with y hy hyD
  intro z x J
  have h := pullback_projection_blocks σ S ((hs y hyD).2.differentiableAt two_ne_zero)
    (A q (S (p z)))
  have hx : (euclideanModelEquiv d).symm x = p z := (euclideanModelEquiv d).symm_apply_apply _
  unfold β
  rw [hx]
  exact (congrArg (fun T ↦ T.submatrix σ.symm σ.symm) hy).trans h

end LeanGeometry.Kahler
