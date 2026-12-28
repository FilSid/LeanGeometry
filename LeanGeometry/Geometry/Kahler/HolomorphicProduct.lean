module

public import LeanGeometry.Geometry.Kahler.RicciDensity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Ricci curvature of a holomorphic Euclidean product

Write the metric isometry in holomorphic charts. Its determinant splits
into a constant, a squared holomorphic Jacobian and the determinant on
the other factor. The complex Hessian kills the first two contributions.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Matrix
open scoped Manifold ContDiff Topology ComplexOrder

local notation "V(" n ")" => (Fin n → ℂ)

variable {n m k : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
  [ChartedSpace V(n) X] [ChartedSpace V(m) N]
  {w : ↥(closedForms n X)} {b : ↥(closedForms m N)}

/-- In the convention ω(u,iv) = 2 Re ⟨u,Gv⟩ the Euclidean block is I/2.
The equivalence specifies how the product coordinates are ordered. -/
@[expose] noncomputable def productMatrix (σ : Fin n ≃ Fin k ⊕ Fin m)
    (B : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (fromBlocks ((2 : ℝ)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℂ)) 0 0 B).submatrix σ σ

/-- Holomorphic coordinates of a product-valued map in a chart of each manifold. -/
@[expose] noncomputable def productCoordinates (σ : Fin n ≃ Fin k ⊕ Fin m)
    (φ : X → V(k) × N) (e : Chart n X) (g : Chart m N) (z : V(n)) : V(n) :=
  fun i ↦ Sum.elim (φ (e.val.symm z)).1 (g.val (φ (e.val.symm z)).2) (σ i)

/-- A global product isometry in holomorphic coordinates. The complex
derivative pulls back the product metric, with no condition on curvature. -/
@[expose] def IsHolomorphicProduct (w : ↥(closedForms n X)) (b : ↥(closedForms m N))
    (σ : Fin n ≃ Fin k ⊕ Fin m) (φ : X ≃ₜ V(k) × N) : Prop :=
  ∀ (e : Chart n X) (g : Chart m N) z, z ∈ e.val.target →
    (φ (e.val.symm z)).2 ∈ g.val.source →
    let F := productCoordinates σ φ e g
    let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
    ContDiffAt ℂ ω F z ∧ metricMatrix w e z =
      Jᴴ * productMatrix σ (metricMatrix b g (g.val (φ (e.val.symm z)).2)) * J

private theorem product_det (σ : Fin n ≃ Fin k ⊕ Fin m)
    (B : Matrix (Fin m) (Fin m) ℂ) (J : Matrix (Fin n) (Fin n) ℂ) :
    (Jᴴ * productMatrix σ B * J).det.re =
      (2 : ℝ)⁻¹ ^ k * (Complex.normSq J.det * B.det.re) := by
  rw [det_mul, det_mul, det_conjTranspose, Complex.star_def, mul_right_comm,
    ← Complex.normSq_eq_conj_mul_self, Complex.re_ofReal_mul, productMatrix,
    det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_smul_of_tower,
    Fintype.card_fin, det_one, smul_mul_assoc, one_mul, Complex.smul_re, smul_eq_mul]
  exact mul_left_comm _ _ _

variable {σ : Fin n ≃ Fin k ⊕ Fin m} {φ : X ≃ₜ V(k) × N}

private theorem jac_smooth {F : V(n) → V(n)} {z : V(n)} (h : ContDiffAt ℂ ω F z) :
    ContDiffAt ℂ ω (fun y ↦ (LinearMap.toMatrix' (fderiv ℂ F y).toLinearMap).det) z := by
  have hd := h.fderiv_right (m := ω) (by simp)
  simp only [Matrix.det_apply']
  refine ContDiffAt.sum fun τ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦ ?_)
  exact contDiffAt_pi.mp (hd.clm_apply (contDiffAt_const (c := Pi.single i 1))) (τ i)

theorem IsHolomorphicProduct.snd_contDiffAt (h : IsHolomorphicProduct w b σ φ)
    (e : Chart n X) (g : Chart m N) {z : V(n)} (hz : z ∈ e.val.target)
    (hg : (φ (e.val.symm z)).2 ∈ g.val.source) :
    ContDiffAt ℂ ω (fun y ↦ g.val (φ (e.val.symm y)).2) z := by
  refine contDiffAt_pi.mpr fun i ↦ ?_
  have hd := contDiffAt_pi.mp (h e g z hz hg).1 (σ.symm (.inr i))
  simpa only [productCoordinates, Equiv.apply_symm_apply, Sum.elim_inr] using hd

variable [IsManifold 𝓘(ℂ, V(n)) ω X] [IsManifold 𝓘(ℂ, V(m)) ω N]

/-- In every chart the Ricci form is pulled back from the second factor. -/
theorem IsHolomorphicProduct.ricci_apply (h : IsHolomorphicProduct w b σ φ)
    (hw : IsPositiveForm w) (hb : IsPositiveForm b)
    (e : Chart n X) (g : Chart m N) {z : V(n)} (hz : z ∈ e.val.target)
    (hg : (φ (e.val.symm z)).2 ∈ g.val.source) (u v : V(n)) :
    let p := fun y ↦ g.val (φ (e.val.symm y)).2
    hw.ricci.val e z ![u,v] =
      hb.ricci.val g (p z) ![fderiv ℂ p z u, fderiv ℂ p z v] := by
  intro p
  let F := productCoordinates σ φ e g
  let J := fun y ↦ LinearMap.toMatrix' (fderiv ℂ F y).toLinearMap
  let D := fun y ↦ (J y).det
  let l := fun y ↦ Real.log (metricMatrix b g y).det.re
  have hd : ContDiffAt ℂ ω D z := jac_smooth (h e g z hz hg).1
  have hj : D z ≠ 0 := by
    have hm := (hw.posDef e hz).det_pos.ne'
    rw [(h e g z hz hg).2, det_mul] at hm
    exact right_ne_zero_of_mul hm
  have hp : p z ∈ g.val.target := g.val.map_source hg
  have hl : ContDiffAt ℝ 2 l (p z) :=
    ((Complex.reCLM.contDiff.contDiffAt.comp (p z)
      (metricMatrix_det_contDiffAt b g hp)).log (hb.det_pos g hp).ne').of_le (by simp)
  have hpd := (h.snd_contDiffAt e g hz hg).of_le (m := 2) (by simp)
  have hnear : ∀ᶠ y in 𝓝 z, (φ (e.val.symm y)).2 ∈ g.val.source :=
    ((φ.continuous.continuousAt.comp (e.val.continuousAt_symm hz)).snd).eventually
      (g.val.open_source.eventually_mem hg)
  have he : (fun y ↦ Real.log (metricMatrix w e y).det.re) =ᶠ[𝓝 z]
      fun y ↦ Real.log ((2 : ℝ)⁻¹ ^ k) +
        ((fun x ↦ Real.log (Complex.normSq (D x))) + (l ∘ p)) y := by
    filter_upwards [e.val.open_target.eventually_mem hz, hnear,
      hd.continuousAt.eventually_ne hj] with y hy hy' hyD
    have hD := Complex.normSq_pos.mpr hyD
    have hB := hb.det_pos g (g.val.map_source hy')
    rw [(h e g y hy hy').2, product_det,
      Real.log_mul (pow_pos (inv_pos.mpr zero_lt_two) k).ne' (mul_pos hD hB).ne',
      Real.log_mul hD.ne' hB.ne']
    rfl
  rw [hw.ricci_apply e hz, hb.ricci_apply g hp, localDDC_congr he,
    localDDC_const_add _ ((fun x ↦ Real.log (Complex.normSq (D x))) + (l ∘ p))]
  unfold localDDC
  rw [extDeriv_dC_add ((contDiffAt_log_normSq hd hj).of_le (by simp))
    (hl.comp z (hpd.restrict_scalars ℝ)), extDeriv_dC_log_normSq_zero hd hj, zero_add,
    ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.neg_apply]
  exact congrArg Neg.neg (extDeriv_dC_comp_complex hl hpd u v)


/-- A single point of positive definite Ricci curvature excludes every
positive-dimensional Euclidean factor. No compactness is used here. -/
theorem IsHolomorphicProduct.eq_zero_of_ricci_pos (h : IsHolomorphicProduct w b σ φ)
    (hw : IsPositiveForm w) (hb : IsPositiveForm b)
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target)
    (hp : ∀ v : V(n), v ≠ 0 → 0 < hw.ricci.val e z ![v, Complex.I • v]) : k = 0 := by
  let y := (φ (e.val.symm z)).2
  let g := achart V(m) y
  have hg : (φ (e.val.symm z)).2 ∈ g.val.source := mem_chart_source _ _
  let p := fun x ↦ g.val (φ (e.val.symm x)).2
  have hi : Function.Injective (fderiv ℂ p z).toLinearMap := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
    by_contra hn
    have hpos := hp v hn
    have hric := h.ricci_apply hw hb e g hz hg v (Complex.I • v)
    change fderiv ℂ p z v = 0 at hv
    change hw.ricci.val e z ![v, Complex.I • v] =
      hb.ricci.val g (p z) ![fderiv ℂ p z v, fderiv ℂ p z (Complex.I • v)] at hric
    rw [hric, hv] at hpos
    exact hpos.ne (((hb.ricci.val g (p z)).map_coord_zero (0 : Fin 2) rfl).symm)
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  have hdim := Fintype.card_congr σ
  simp only [Module.finrank_pi, Fintype.card_fin, Fintype.card_sum] at hle hdim
  omega

/-- The post-splitting implication of Xu–Zhang Corollary 1.3. The point
and its chart need not satisfy any uniform lower bound. -/
theorem IsHolomorphicProduct.compactSpace_of_ricci_pos [CompactSpace N]
    (h : IsHolomorphicProduct w b σ φ) (hw : IsPositiveForm w) (hb : IsPositiveForm b)
    (hp : ∃ (e : Chart n X) (z : V(n)), z ∈ e.val.target ∧
      ∀ v : V(n), v ≠ 0 → 0 < hw.ricci.val e z ![v, Complex.I • v]) : CompactSpace X := by
  obtain ⟨e, z, hz, hp⟩ := hp
  have hk := h.eq_zero_of_ricci_pos hw hb e hz hp
  subst k
  exact φ.symm.compactSpace

end LeanGeometry.Kahler
