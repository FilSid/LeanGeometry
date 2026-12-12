module

public import LeanGeometry.GMT.QValued.DLSVariationCompact
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith

/-! # Rank-one deformation of the source and its inverse -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m : ℕ} {Ω : Opens (Source m)} {ρ : Source m → ℝ} {t : ℝ}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

/-- The infinitesimal change of variables of a rank-one deformation. -/
@[expose] def dlsShear (t : ℝ) (u : Source m →L[ℝ] ℝ) (w : Source m) :
    Source m →L[ℝ] Source m :=
  ContinuousLinearMap.id ℝ (Source m) + t • u.smulRight w

theorem dlsShear_apply (t : ℝ) (u : Source m →L[ℝ] ℝ) (w v : Source m) :
    dlsShear t u w v = v + (t * u v) • w := by
  simp only [dlsShear,add_apply,ContinuousLinearMap.id_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,mul_smul]

/-- The matrix determinant lemma, specialized to one moving component. -/
theorem dlsShear_det (t : ℝ) (u : Source m →L[ℝ] ℝ) (w : Source m) :
    (dlsShear t u w).det = 1 + t * u w := by
  let e := EuclideanSpace.basisFun (Fin m) ℝ
  let p (j : Fin m) := t * u (e j)
  have he : LinearMap.toMatrix e.toBasis e.toBasis (dlsShear t u w).toLinearMap =
      1 + Matrix.replicateCol Unit w.ofLp * Matrix.replicateRow Unit p := by
    ext i j
    rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply]
    change e.repr (dlsShear t u w (e j)) i = _
    rw [dlsShear_apply,map_add,map_smul]
    simp [p,e,Matrix.mul_apply,Matrix.one_apply,mul_comm]
  change LinearMap.det (dlsShear t u w).toLinearMap = _
  rw [← LinearMap.det_toMatrix e.toBasis,he,Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hu := congrArg u (e.sum_repr w)
  rw [map_sum] at hu
  rw [← hu,Finset.mul_sum,dotProduct]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [p,map_smul,e,smul_eq_mul,EuclideanSpace.basisFun_repr]
  ring

private theorem shear_inv {u : Source m →L[ℝ] ℝ} {w : Source m} {s t : ℝ}
    (h : t + s * (1 + t * u w) = 0) :
    Function.LeftInverse (dlsShear s u w) (dlsShear t u w) := by
  intro v
  rw [dlsShear_apply,dlsShear_apply,map_add,map_smul,smul_eq_mul,add_assoc,← add_smul]
  have he : t * u v + s * (u v + t * u v * u w) = 0 := by
    linear_combination u v * h
  rw [he,zero_smul,add_zero]

theorem dlsShear_equiv {u : Source m →L[ℝ] ℝ} {w : Source m} (h : 1 + t * u w ≠ 0) :
    ∃ A : Source m ≃L[ℝ] Source m,
      A.toContinuousLinearMap = dlsShear t u w ∧
      A.symm.toContinuousLinearMap = dlsShear (-t / (1+t*u w)) u w := by
  let s := -t / (1+t*u w)
  have h₁ : t + s * (1+t*u w) = 0 := by unfold s; field_simp; ring
  have h₂ : s + t * (1+s*u w) = 0 := by unfold s; field_simp; ring
  exact ⟨ContinuousLinearEquiv.equivOfInverse (dlsShear t u w) (dlsShear s u w)
    (shear_inv h₁) (shear_inv h₂),rfl,rfl⟩

theorem dls_shear_homeo {K : ℝ≥0} (h : LipschitzWith K ρ) {w : Source m}
    (hw : ‖w‖ = 1) (ht : |t| * K < 1) :
    ∃ Φ : Source m ≃ₜ Source m, ∀ y, Φ y = y + t • ρ y • w := by
  let F (y : Source m) := y + t • ρ y • w
  let I := ContinuousLinearEquiv.refl ℝ (Source m)
  have H : ApproximatesLinearOn F (I : Source m →L[ℝ] Source m) univ (‖t‖₊ * K) := by
    intro x _ y _
    change ‖(x + t • ρ x • w) - (y + t • ρ y • w) - (x - y)‖ ≤ _
    rw [add_sub_add_comm,add_sub_cancel_left,← smul_sub,← sub_smul,norm_smul,norm_smul,hw,
      mul_one,NNReal.coe_mul,coe_nnnorm,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [dist_eq_norm] using h.dist_le_mul x y) (norm_nonneg _)
  have hsmall : Subsingleton (Source m) ∨ ‖t‖₊ * K <
      ‖(I.symm : Source m →L[ℝ] Source m)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial (Source m) with h'|h'
    · exact Or.inl h'
    right
    change _ < ‖ContinuousLinearMap.id ℝ (Source m)‖₊⁻¹
    rw [ContinuousLinearMap.nnnorm_id,inv_one]
    exact NNReal.coe_lt_coe.mp (by simpa only [NNReal.coe_mul,NNReal.coe_one,
      coe_nnnorm,Real.norm_eq_abs] using ht)
  exact ⟨H.toHomeomorph F hsmall,fun _ => rfl⟩

end LeanGeometry.QValued
