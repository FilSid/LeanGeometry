module

public import LeanGeometry.Geometry.Kahler.HolomorphicProduct
public import LeanGeometry.Geometry.Kahler.RicciContraction

/-! # Scalar curvature under a holomorphic Euclidean splitting -/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix
open scoped Manifold ContDiff ComplexOrder

local notation "V(" n ")" => (Fin n → ℂ)

variable {n m k : ℕ}

private theorem product_inverse (σ : Fin n ≃ Fin k ⊕ Fin m)
    {B : Matrix (Fin m) (Fin m) ℂ} (hb : IsUnit B.det) :
    (productMatrix σ B)⁻¹ =
      (fromBlocks ((2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℂ)) 0 0 B⁻¹).submatrix σ σ := by
  apply inv_eq_left_inv
  rw [productMatrix, submatrix_mul_equiv, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, smul_mul_assoc, Matrix.one_mul,
    smul_inv_smul₀ (two_ne_zero : (2 : ℝ) ≠ 0), B.nonsing_inv_mul hb, fromBlocks_one,
    submatrix_one_equiv]

private theorem trace_product_pullback (σ : Fin n ≃ Fin k ⊕ Fin m)
    {J : Matrix (Fin n) (Fin n) ℂ} {B : Matrix (Fin m) (Fin m) ℂ}
    (hj : IsUnit J.det) (hb : IsUnit B.det) (R : Matrix (Fin m) (Fin m) ℂ) :
    let D := J.submatrix (fun i ↦ σ.symm (.inr i)) id
    ((Jᴴ * productMatrix σ B * J)⁻¹ * (Dᴴ * R * D)).trace = (B⁻¹ * R).trace := by
  intro D
  have hj' : IsUnit Jᴴ.det := by rw [det_conjTranspose]; exact hj.star
  have h : J * (Jᴴ * productMatrix σ B * J)⁻¹ * Jᴴ = (productMatrix σ B)⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
      J.mul_nonsing_inv hj, Matrix.one_mul, Matrix.mul_assoc,
      Jᴴ.nonsing_inv_mul hj', Matrix.mul_one]
  have hD : D * (Jᴴ * productMatrix σ B * J)⁻¹ * Dᴴ = B⁻¹ := by
    let i := fun j ↦ σ.symm (.inr j)
    change (J * (Jᴴ * productMatrix σ B * J)⁻¹ * Jᴴ).submatrix i i = B⁻¹
    rw [h, product_inverse σ hb]
    ext u v
    simp only [submatrix_apply, i, Equiv.apply_symm_apply, fromBlocks_apply₂₂]
  rw [← Matrix.mul_assoc _ _ D, trace_mul_cycle, ← Matrix.mul_assoc,
    hD]

variable {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
  [ChartedSpace V(n) X] [ChartedSpace V(m) N]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [IsManifold 𝓘(ℂ, V(m)) ω N]
  {w : ↥(closedForms n X)} {b : ↥(closedForms m N)}
  {σ : Fin n ≃ Fin k ⊕ Fin m} {φ : X ≃ₜ V(k) × N}

/-- The scalar curvature is the complex trace of the Ricci form, in the
same convention as `KAWA.scalarCurvature` on a compact factor. -/
@[expose] noncomputable def IsPositiveForm.scalar (hw : IsPositiveForm w) (x : X) : ℝ :=
  preferredTrace w hw.ricci.val x

theorem IsPositiveForm.scalar_eq [T2Space X] [CompactSpace X] (hw : IsPositiveForm w) :
    hw.scalar = scalarCurvature w hw := by
  funext x
  rw [scalar, hw.ricci_eq]
  rfl

/-- The Euclidean factor contributes zero to the scalar curvature, also
when either factor is zero dimensional. -/
theorem IsHolomorphicProduct.scalar_eq (h : IsHolomorphicProduct w b σ φ)
    (hw : IsPositiveForm w) (hb : IsPositiveForm b) (x : X) :
    hw.scalar x = hb.scalar (φ x).2 := by
  let e := achart V(n) x
  let g := achart V(m) (φ x).2
  let z := e.val x
  let F := productCoordinates σ φ e g
  let p := fun y ↦ g.val (φ (e.val.symm y)).2
  let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
  let D := LinearMap.toMatrix' (fderiv ℂ p z).toLinearMap
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz : z ∈ e.val.target := e.val.map_source hx
  have he : e.val.symm z = x := e.val.left_inv hx
  have hg : (φ (e.val.symm z)).2 ∈ g.val.source := by rw [he]; exact mem_chart_source _ _
  have hp : p z ∈ g.val.target := g.val.map_source hg
  obtain ⟨hF, hm⟩ := h e g z hz hg
  have hj : IsUnit J.det := by
    have hpos := (hw.posDef e hz).det_pos.ne'
    rw [hm, det_mul] at hpos
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hpos)
  have hD : D = J.submatrix (fun i ↦ σ.symm (.inr i)) id := by
    let P : V(n) →L[ℂ] V(m) := ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.proj (σ.symm (.inr i))
    have hpF : p = P ∘ F := by
      funext y i
      change p y i = F y (σ.symm (.inr i))
      simp only [F, productCoordinates, Equiv.apply_symm_apply, Sum.elim_inr, p]
    unfold D
    rw [hpF, fderiv_comp z P.differentiableAt (hF.differentiableAt (by simp)), P.fderiv]
    rfl
  have hR : metricMatrix hw.ricci e z = Dᴴ * metricMatrix hb.ricci g (p z) * D := by
    refine metricMatrix_eq_of_eval _ _ fun u v ↦ ?_
    have hd (a : V(n)) : D *ᵥ a = fderiv ℂ p z a := LinearMap.toMatrix'_mulVec _ _
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star u) Dᴴ,
      ← star_mulVec, hd, hd, ← metricMatrix_eval _ g hp]
    exact h.ricci_apply hw hb e g hz hg u v
  change ((metricMatrix w e z)⁻¹ * metricMatrix hw.ricci e z).trace.re =
    ((metricMatrix b g (g.val (φ x).2))⁻¹ * metricMatrix hb.ricci g (g.val (φ x).2)).trace.re
  have hpx : g.val (φ x).2 = p z := by unfold p; rw [he]
  rw [hpx, hR, hD, hm]
  exact congrArg Complex.re (trace_product_pullback σ hj
    (isUnit_iff_ne_zero.mpr (hb.posDef g hp).det_pos.ne') (metricMatrix hb.ricci g (p z)))

end LeanGeometry.Kahler
