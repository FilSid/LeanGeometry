module

public import LeanGeometry.Geometry.Kahler.ProductEinstein
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The real metric in the constant-scalar product

The Euclidean block of the complex metric has coefficient 1/2. In the
real metric ω(·,i·) this gives the unit Euclidean pairing on 2k real
coordinates. The same product isometry then gives the real product with
the compact Einstein metric.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix
open scoped Manifold ContDiff RealInnerProductSpace

local notation "V(" n ")" => (Fin n → ℂ)
local notation "R(" n ")" => EuclideanSpace ℝ (Fin (2 * n))

variable {n m k : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
  [ChartedSpace V(n) X] [ChartedSpace V(m) N]
  {w : ↥(closedForms n X)} {b : ↥(closedForms m N)}
  {σ : Fin n ≃ Fin k ⊕ Fin m} {φ : X ≃ₜ V(k) × N}

private theorem euclidean_real (k : ℕ) :
    ∃ T : V(k) ≃L[ℝ] R(k), ∀ u v : V(k), ⟪T u, T v⟫ = (star u ⬝ᵥ v).re := by
  let E := EuclideanSpace ℂ (Fin k)
  have hd : Module.finrank ℝ E = 2 * k := by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex,
      finrank_euclideanSpace_fin]
  let L := ((stdOrthonormalBasis ℝ E).reindex (finCongr hd)).repr
  refine ⟨(euclideanModelEquiv k).trans L.toContinuousLinearEquiv, fun u v ↦ ?_⟩
  change ⟪L (euclideanModelEquiv k u), L (euclideanModelEquiv k v)⟫ = _
  rw [L.inner_map_map, PiLp.inner_apply, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ⟪u i, v i⟫ = (star (u i) * v i).re
  rw [mul_comm]
  rfl

private theorem block_real (σ : Fin n ≃ Fin k ⊕ Fin m) (B : Matrix (Fin m) (Fin m) ℂ)
    (u v : V(n)) :
    let p := fun x : V(n) ↦ fun i ↦ x (σ.symm (.inl i))
    let q := fun x : V(n) ↦ fun i ↦ x (σ.symm (.inr i))
    2 * (star u ⬝ᵥ (productMatrix σ B *ᵥ v)).re =
      2 * (star (q u) ⬝ᵥ (B *ᵥ q v)).re + (star (p u) ⬝ᵥ p v).re := by
  intro p q
  have hh : star u ⬝ᵥ (productMatrix σ B *ᵥ v) =
      ((2 : ℝ)⁻¹ • (star (p u) ⬝ᵥ p v)) + (star (q u) ⬝ᵥ (B *ᵥ q v)) := by
    rw [productMatrix, submatrix_mulVec_equiv, ← comp_equiv_dotProduct_comp_equiv
      _ _ σ.symm, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
      fromBlocks_mulVec, smul_mulVec, one_mulVec, zero_mulVec, add_zero,
      zero_mulVec, zero_add, ← dotProduct_smul]
    unfold dotProduct
    rw [Fintype.sum_sum_type]
    rfl
  rw [hh, Complex.add_re, Complex.smul_re, smul_eq_mul]
  ring

/-- A global real product isometry. In every pair of charts the real
derivative pulls back the sum of the two real metrics. -/
@[expose] def IsRealProduct (w : ↥(closedForms n X)) (b : ↥(closedForms m N))
    (ψ : X ≃ₜ N × R(k)) : Prop :=
  ∀ (e : Chart n X) (g : Chart m N) z, z ∈ e.val.target →
    (ψ (e.val.symm z)).1 ∈ g.val.source →
    let q := fun x ↦ g.val (ψ (e.val.symm x)).1
    let p := fun x ↦ (ψ (e.val.symm x)).2
    ContDiffAt ℝ ∞ q z ∧ ContDiffAt ℝ ∞ p z ∧
      ∀ u v : V(n), w.val e z ![u,Complex.I • v] =
        b.val g (q z) ![fderiv ℝ q z u,Complex.I • fderiv ℝ q z v] +
          ⟪fderiv ℝ p z u,fderiv ℝ p z v⟫

/-- In the real metric the flat factor has dimension 2k and unit coefficient. -/
theorem IsHolomorphicProduct.real_product_norm (h : IsHolomorphicProduct w b σ φ) :
    ∃ ψ : X ≃ₜ N × R(k), (∀ x, (ψ x).1 = (φ x).2) ∧
      (∀ x, ‖(ψ x).2‖ ^ 2 = ∑ i, ‖(φ x).1 i‖ ^ 2) ∧ IsRealProduct w b ψ := by
  obtain ⟨T,hT⟩ := euclidean_real k
  let ψ := (φ.trans (Homeomorph.prodComm _ _)).trans
    ((Homeomorph.refl N).prodCongr T.toHomeomorph)
  refine ⟨ψ, fun _ ↦ rfl, ?_, ?_⟩
  · intro x
    change ‖T (φ x).1‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, hT, dotProduct, Complex.re_sum]
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  intro e g z hz hg
  let F := productCoordinates σ φ e g
  let P : V(n) →L[ℂ] V(k) := ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.proj (σ.symm (.inl i))
  let Q : V(n) →L[ℂ] V(m) := ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.proj (σ.symm (.inr i))
  let q := fun x ↦ g.val (φ (e.val.symm x)).2
  let p := fun x ↦ T (φ (e.val.symm x)).1
  let A := (T.toContinuousLinearMap).comp (P.restrictScalars ℝ)
  have hq : q = Q ∘ F := by
    funext x i
    change q x i = F x (σ.symm (.inr i))
    simp only [F, productCoordinates, Equiv.apply_symm_apply, Sum.elim_inr, q]
  have hp : p = A ∘ F := by
    funext x
    change T _ = T (P (F x))
    apply congrArg T
    funext i
    change (φ (e.val.symm x)).1 i = F x (σ.symm (.inl i))
    simp only [F, productCoordinates, Equiv.apply_symm_apply, Sum.elim_inl]
  obtain ⟨hF,hm⟩ := h e g z hz hg
  have hs : ContDiffAt ℝ ∞ F z := (hF.restrict_scalars ℝ).of_le (by simp)
  have hd := (hF.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
  have hdq : HasFDerivAt q ((Q.restrictScalars ℝ).comp
      ((fderiv ℂ F z).restrictScalars ℝ)) z := by
    rw [hq]
    exact (Q.restrictScalars ℝ).hasFDerivAt.comp z hd
  have hdp : HasFDerivAt p (A.comp ((fderiv ℂ F z).restrictScalars ℝ)) z := by
    rw [hp]
    exact A.hasFDerivAt.comp z hd
  refine ⟨?_, ?_, ?_⟩
  · change ContDiffAt ℝ ∞ q z
    rw [hq]
    exact (Q.restrictScalars ℝ).contDiff.contDiffAt.comp z hs
  · change ContDiffAt ℝ ∞ p z
    rw [hp]
    exact A.contDiff.contDiffAt.comp z hs
  intro u v
  change w.val e z ![u,Complex.I • v] =
    b.val g (q z) ![fderiv ℝ q z u,Complex.I • fderiv ℝ q z v] +
      ⟪fderiv ℝ p z u,fderiv ℝ p z v⟫
  let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
  have hJ (x : V(n)) : J *ᵥ x = fderiv ℂ F z x := LinearMap.toMatrix'_mulVec _ _
  have ht : q z ∈ g.val.target := g.val.map_source hg
  rw [hdq.fderiv, hdp.fderiv, metricMatrix_eval w e hz, hm, metricMatrix_eval b g ht,
    mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.I_mul_im, mulVec_smul,
    dotProduct_smul, smul_eq_mul, Complex.I_mul_im]
  change 2 * (star u ⬝ᵥ ((Jᴴ * productMatrix σ (metricMatrix b g (q z)) * J) *ᵥ v)).re =
    2 * (star (Q (fderiv ℂ F z u)) ⬝ᵥ (metricMatrix b g (q z) *ᵥ Q (fderiv ℂ F z v))).re +
      ⟪T (P (fderiv ℂ F z u)), T (P (fderiv ℂ F z v))⟫
  rw [hT, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star u) Jᴴ,
    ← star_mulVec, hJ, hJ]
  exact block_real σ _ _ _

/-- In the real metric the flat factor has dimension 2k and unit coefficient. -/
theorem IsHolomorphicProduct.real_product (h : IsHolomorphicProduct w b σ φ) :
    ∃ ψ : X ≃ₜ N × R(k), (∀ x, (ψ x).1 = (φ x).2) ∧ IsRealProduct w b ψ := by
  obtain ⟨ψ, hψ, -, hp⟩ := h.real_product_norm
  exact ⟨ψ, hψ, hp⟩

end LeanGeometry.Kahler
