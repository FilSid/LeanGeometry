module

public import LeanGeometry.Bridges.Kahler.PrimitiveRestriction

/-! # Pulling back a common weak potential from a local section

A single holomorphic section on a base ball determines a weak Levi
matrix there. On every ambient chart over that ball the limiting
matrix agrees almost everywhere with the pullback of this same matrix.
No choice of product coordinates along an entire fiber is used.
-/

public section
namespace LeanGeometry.Kahler

open Filter MeasureTheory TopologicalSpace Set KAWA Matrix Complex
open scoped Distributions Topology Manifold ContDiff ComplexOrder

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V(" k ")" => (Fin k → ℂ)
local notation "E(" k ")" => EuclideanSpace ℂ (Fin k)

/-- A local section computes the base determinant and all its pullbacks
through equality of scalar potentials on the corresponding domains. -/
theorem ae_limit_pullback_of_section (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    {a : ℝ} (ha : 0 < a) {U : ℝ → X → ℝ} {g : X → ℝ}
    (hU : TendstoLocallyUniformly U g atTop)
    (hd : ∀ (s : ℝ) (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℝ 2 (U s ∘ e.val.symm) z ∧ ∀ u v,
        Real.exp (-2 * a * s) * pullbackPairing w (Φ s) e z u v =
          Real.exp (-2 * a * s) * w.val e z ![u,v] + localDDC (U s ∘ e.val.symm) z ![u,v])
    (hm : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V(n),
      let H (t : ℝ) := Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t)
    (B : Opens E(d)) (q : Chart n X) (S : V(d) → V(n)) (b : E(d) → ℝ)
    (hS : ∀ x ∈ B, S ((euclideanModelEquiv d).symm x) ∈ q.val.target ∧
      ContDiffAt ℂ 2 S ((euclideanModelEquiv d).symm x))
    (hb : ∀ x ∈ B, g (q.val.symm (S ((euclideanModelEquiv d).symm x))) = b x) :
    let A e z := limUnder atTop (rescaledMetricMatrix w Φ a e z)
    let β := fun x : E(d) ↦
      let u := (euclideanModelEquiv d).symm x
      let J := LinearMap.toMatrix' (fderiv ℂ S u).toLinearMap
      Jᴴ * A q (S u) * J
    (∀ x ∈ B, (β x).PosSemidef) ∧
    (∀ v : V(d), let L := fun x ↦ 2 * (star v ⬝ᵥ (β x *ᵥ v)).re
      LocallyIntegrableOn L B volume ∧ ∀ η : 𝓓(B, ℝ),
        (∫ x, weakLevi η (euclideanModelEquiv d v) x * b x) = ∫ x, η x * L x) ∧
    ∀ (e : Chart n X) (D : Opens E(n)) (P : V(n) → V(d)),
      (∀ y ∈ D, let z := (euclideanModelEquiv n).symm y
        z ∈ e.val.target ∧ ContDiffAt ℂ 2 P z ∧ euclideanModelEquiv d (P z) ∈ B ∧
          g (e.val.symm z) = b (euclideanModelEquiv d (P z))) →
      ∀ᵐ y ∂volume.restrict D, let z := (euclideanModelEquiv n).symm y
        let R := LinearMap.toMatrix' (fderiv ℂ P z).toLinearMap
        A e z = Rᴴ * β (euclideanModelEquiv d (P z)) * R := by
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
  intro e D P hP
  let Z := (euclideanModelEquiv n).symm
  have hs (y : E(n)) (hy : y ∈ D) :
      S (P (Z y)) ∈ q.val.target ∧ ContDiffAt ℂ 2 S (P (Z y)) := by
    have h := hS _ (hP y hy).2.2.1
    rw [(euclideanModelEquiv d).symm_apply_apply] at h
    exact h
  have hR (y : E(n)) (hy : y ∈ D) :
      (S ∘ P) (Z y) ∈ q.val.target ∧ ContDiffAt ℂ 2 (S ∘ P) (Z y) :=
    ⟨(hs y hy).1,(hs y hy).2.comp (Z y) (hP y hy).2.1⟩
  have hEq (y : E(n)) (hy : y ∈ D) : g (e.val.symm (id (Z y))) =
      g (q.val.symm ((S ∘ P) (Z y))) := by
    have h := hb _ (hP y hy).2.2.1
    rw [(euclideanModelEquiv d).symm_apply_apply] at h
    exact (hP y hy).2.2.2.trans h.symm
  have ht := ae_eq_pullbacks_of_eqOn w Φ ha hU hd hm D e q id (S ∘ P)
    (fun y hy ↦ ⟨(hP y hy).1,contDiffAt_id⟩) hR hEq
  filter_upwards [ht,ae_restrict_mem D.isOpen.measurableSet] with y hy hyD
  intro z R
  let J := LinearMap.toMatrix' (fderiv ℂ (S ∘ P) z).toLinearMap
  let M := LinearMap.toMatrix' (fderiv ℂ S (P z)).toLinearMap
  have hJ : J = M * R := by
    unfold J
    rw [fderiv_comp z ((hs y hyD).2.differentiableAt two_ne_zero)
      ((hP y hyD).2.1.differentiableAt two_ne_zero)]
    exact LinearMap.toMatrix'_comp _ _
  have hh : A e z = Jᴴ * A q (S (P z)) * J := by
    simp only [fderiv_id,ContinuousLinearMap.coe_id,LinearMap.toMatrix'_id,conjTranspose_one,
      Matrix.one_mul,Matrix.mul_one,id_eq] at hy
    exact hy
  rw [hh,hJ,conjTranspose_mul]
  simp only [β,(euclideanModelEquiv d).symm_apply_apply,M,Matrix.mul_assoc]

end LeanGeometry.Kahler
