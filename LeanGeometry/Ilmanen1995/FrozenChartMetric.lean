module

public import LeanGeometry.Ilmanen1995.SurfaceSmoothingProfiles
public import LeanGeometry.Ilmanen1995.MaterialNormalField
import all LeanGeometry.Ilmanen1995.MaterialNormalField
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The inverse Gram form in product coordinates -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff NNReal Topology

namespace SurfaceSchauder

open MeasureTheory
open scoped InnerProductSpace

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {L : Plane →L[ℝ] E}

open Huisken1990

private noncomputable def inverseMetric (L : Plane →L[ℝ] E) :=
  (Matrix.gram ℝ (fun i ↦ L (frame i)))⁻¹

private noncomputable def areaFactor (L : Plane →L[ℝ] E) :=
  Real.sqrt (Matrix.gram ℝ (fun i ↦ L (frame i))).det

private noncomputable def raised (L : Plane →L[ℝ] E) (d : Plane →L[ℝ] ℝ) (i : Fin 2) : ℝ :=
  ∑ j, inverseMetric L i j * d (frame j)

omit [FiniteDimensional ℝ E] in
private theorem inverseMetric_symm (L : Plane →L[ℝ] E) (i j : Fin 2) :
    inverseMetric L i j = inverseMetric L j i := by
  have ht : (Matrix.gram ℝ (fun k ↦ L (frame k))).transpose =
      Matrix.gram ℝ (fun k ↦ L (frame k)) := by
    ext i j
    exact real_inner_comm _ _
  have hi : (inverseMetric L).transpose = inverseMetric L := by
    rw [inverseMetric,Matrix.transpose_nonsing_inv,ht]
  exact congrFun (congrFun hi j) i

omit [FiniteDimensional ℝ E] in
private theorem raised_pair (L : Plane →L[ℝ] E) (f g : Plane →L[ℝ] ℝ) :
    (∑ i, f (frame i)*raised L g i) = ∑ i, g (frame i)*raised L f i := by
  simp only [raised,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [inverseMetric_symm L j i]; ring

private noncomputable def coord : Fin 2 → Plane →L[ℝ] ℝ :=
  ![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ]

private theorem coord_sum (v : Plane) :
    ∑ i, coord i v • frame i = v := by
  rw [Fin.sum_univ_two]
  change v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) = v
  ext <;> simp

private theorem coord_frame (i j : Fin 2) :
    coord i (frame j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

omit [FiniteDimensional ℝ E] in
private theorem frame_rank (hl : Injective L) :
    LinearIndependent ℝ (fun i ↦ L (frame i)) := by
  rw [frame_eq_basis]
  exact (Module.Basis.finTwoProd ℝ).linearIndependent.map' L.toLinearMap
    (LinearMap.ker_eq_bot.mpr hl)

omit [FiniteDimensional ℝ E] in
private theorem areaFactor_pos (hl : Injective L) : 0 < areaFactor L :=
  Real.sqrt_pos.mpr (Matrix.posDef_gram_of_linearIndependent (frame_rank hl)).det_pos

omit [FiniteDimensional ℝ E] in
private theorem raised_gram (hl : Injective L) (i : Fin 2) (v : Plane) :
    (∑ j, inverseMetric L i j * ⟪L v,L (frame j)⟫_ℝ) = coord i v := by
  let g := Matrix.gram ℝ (fun i ↦ L (frame i))
  have he : inverseMetric L * g = 1 :=
    g.nonsing_inv_mul (isUnit_iff_ne_zero.mpr
      (Matrix.posDef_gram_of_linearIndependent (frame_rank hl)).det_pos.ne')
  have hv : L v = ∑ k, coord k v • L (frame k) := by
    simpa only [map_sum,map_smul] using congrArg L (coord_sum v).symm
  simp only [hv,sum_inner,real_inner_smul_left,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ k, coord k v * (inverseMetric L * g) i k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [real_inner_comm]
      unfold g
      rw [Matrix.gram_apply]
      ring
    _ = _ := by rw [he]; simp [Matrix.one_apply]

omit [FiniteDimensional ℝ E] in
private theorem smooth_metric (hl : Injective L) :
    ContDiffAt ℝ ∞ (areaFactor (E := E)) L ∧
    ∀ i j : Fin 2, ContDiffAt ℝ ∞ (fun M ↦ inverseMetric M i j) L := by
  let g (M : Plane →L[ℝ] E) := Matrix.gram ℝ (fun i ↦ M (frame i))
  have hv (i : Fin 2) : ContDiffAt ℝ ∞ (fun M : Plane →L[ℝ] E ↦ M (frame i)) L :=
    contDiffAt_id.clm_apply contDiffAt_const
  have hg (i j : Fin 2) : ContDiffAt ℝ ∞ (fun M ↦ g M i j) L :=
    (hv i).inner ℝ (hv j)
  have det {G : (Plane →L[ℝ] E) → Matrix (Fin 2) (Fin 2) ℝ}
      (h : ∀ i j, ContDiffAt ℝ ∞ (fun M ↦ G M i j) L) :
      ContDiffAt ℝ ∞ (fun M ↦ (G M).det) L := by
    simp_rw [Matrix.det_fin_two]
    exact ((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))
  have hd : (g L).det ≠ 0 := (Matrix.posDef_gram_of_linearIndependent (frame_rank hl)).det_pos.ne'
  refine ⟨(det hg).sqrt hd,?_⟩
  intro i j
  change ContDiffAt ℝ ∞ (fun M ↦ (g M)⁻¹ i j) L
  simp_rw [Matrix.inv_def,Matrix.smul_apply,Ring.inverse_eq_inv,smul_eq_mul,Matrix.adjugate_apply]
  apply ((det hg).inv hd).mul
  apply det
  intro a b
  by_cases he : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simpa only [Matrix.updateRow_ne he] using hg a b

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
