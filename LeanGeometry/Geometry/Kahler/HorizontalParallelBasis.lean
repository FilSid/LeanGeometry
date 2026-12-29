module

public import LeanGeometry.Geometry.Kahler.ShrinkerRealKoszul
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Trace

/-! # Complex orthonormal vectors in a horizontal fiber

At a point of the chart the complex metric matrix is half the Hermitian
pairing whose real part gives the real metric. Use this scaled pairing
on the image of the projection, whose dimension is the specified trace.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Matrix
open scoped ComplexOrder

variable {n d : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "T" => euclideanModelEquiv n

private theorem complex_basis {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] (B : Submodule ℂ F)
    (hn : Module.finrank ℂ B = d) :
    ∃ U : Fin d → F, (∀ i, U i ∈ B) ∧
      ∀ i j, inner ℂ (U i) (U j) = if i = j then 1 else 0 := by
  let b := (stdOrthonormalBasis ℂ B).reindex (finCongr hn)
  exact ⟨fun i ↦ (b i).val, fun i ↦ (b i).property, b.inner_eq_ite⟩

private theorem complex_expansion {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] (B : Submodule ℂ F)
    (hn : Module.finrank ℂ B = d) (U : Fin d → F) (hm : ∀ i, U i ∈ B)
    (hu : ∀ i j, inner ℂ (U i) (U j) = if i = j then 1 else 0) (v : F) (hv : v ∈ B) :
    v = ∑ i, inner ℂ (U i) v • U i := by
  let a := fun i ↦ (⟨U i, hm i⟩ : B)
  have ha : Orthonormal ℂ a := orthonormal_iff_ite.mpr hu
  have hs := ha.linearIndependent.span_eq_top_of_card_eq_finrank'
    ((Fintype.card_fin d).trans hn.symm)
  let b := OrthonormalBasis.mk ha hs.ge
  have hb : ⇑b = a := OrthonormalBasis.coe_mk _ _
  have h := congrArg B.subtype (b.sum_repr' ⟨v, hv⟩)
  rw [map_sum, hb] at h
  simp only [map_smul] at h
  exact h.symm

private theorem projection_rank {P : M} (hp : P ^ 2 = P) (ht : P.trace = (d : ℂ)) :
    Module.finrank ℂ (LinearMap.range P.mulVecLin) = d := by
  have h : LinearMap.IsProj (LinearMap.range P.mulVecLin) P.mulVecLin := by
    refine ⟨fun u ↦ ⟨u,rfl⟩, ?_⟩
    rintro _ ⟨u,rfl⟩
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← sq, hp]
  apply Nat.cast_injective (R := ℂ)
  rw [← h.trace, ← Matrix.toLin'_apply', Matrix.trace_toLin'_eq, ht]

private theorem orthonormal_columns {A P : M} (hA : A.PosDef) (hp : P ^ 2 = P)
    (ht : P.trace = (d : ℂ)) :
    ∃ U : Fin d → V, (∀ i, P *ᵥ U i = U i) ∧
      ∀ i j, star (U i) ⬝ᵥ (A *ᵥ U j) = if i = j then 1 else 0 := by
  let B := LinearMap.range P.mulVecLin
  have hn := projection_rank hp ht
  obtain ⟨U, hm, hu⟩ := @complex_basis d V (A.toNormedAddCommGroup hA)
    (A.toInnerProductSpace hA.posSemidef) (inferInstanceAs (FiniteDimensional ℂ V)) B hn
  refine ⟨U, fun i ↦ ?_, fun i j ↦ ?_⟩
  · obtain ⟨p,hp'⟩ := hm i
    rw [← hp', mulVecLin_apply, mulVec_mulVec, ← sq, hp]
  rw [dotProduct_comm]
  exact hu i j

private theorem expand_columns {A P : M} (hA : A.PosDef) (hp : P ^ 2 = P)
    (ht : P.trace = (d : ℂ)) (U : Fin d → V) (hi : ∀ i, P *ᵥ U i = U i)
    (hU : ∀ i j, star (U i) ⬝ᵥ (A *ᵥ U j) = if i = j then 1 else 0)
    (v : V) (hv : P *ᵥ v = v) :
    v = ∑ i, (star (U i) ⬝ᵥ (A *ᵥ v)) • U i := by
  have h := @complex_expansion d V (A.toNormedAddCommGroup hA)
    (A.toInnerProductSpace hA.posSemidef) (inferInstanceAs (FiniteDimensional ℂ V))
    (LinearMap.range P.mulVecLin) (projection_rank hp ht) U (fun i ↦ ⟨_, hi i⟩)
    (fun i j ↦ (dotProduct_comm _ _).trans (hU i j)) v ⟨v,hv⟩
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  exact congrArg (· • U i) (dotProduct_comm _ _)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}

/-- The image of an idempotent of complex trace d has d unit vectors
orthogonal to each other and to their complex rotations. -/
theorem IsPositiveForm.exists_orthonormal_of_projection (hw : IsPositiveForm w)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (P : M)
    (hp : P ^ 2 = P) (ht : P.trace = (d : ℂ)) :
    ∃ U : Fin d → E, (∀ i, P *ᵥ S (U i) = S (U i)) ∧
      (∀ i j, chartRealMetric w e (T z) (U i) (U j) = if i = j then 1 else 0) ∧
      ∀ i j, chartRealMetric w e (T z) (U i) (I • U j) = 0 := by
  have hA := hw.posDef e hz
  obtain ⟨U, hi, hU⟩ := orthonormal_columns (hA.add hA) hp ht
  refine ⟨fun i ↦ T (U i), fun i ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [ContinuousLinearEquiv.symm_apply_apply, hi]
  · have hr := congrArg Complex.re (hU i j)
    simp only [add_mulVec, dotProduct_add, add_re, apply_ite Complex.re,
      one_re, zero_re] at hr
    rw [← two_mul] at hr
    rw [chartRealMetric, realMetricPairing_apply, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply,
      metricMatrix_eval w e hz, mulVec_smul, dotProduct_smul, smul_eq_mul, I_mul_im]
    exact hr
  · have hr := congrArg Complex.im (hU i j)
    simp only [add_mulVec, dotProduct_add, add_im, apply_ite Complex.im,
      one_im, zero_im, ite_self] at hr
    rw [← two_mul] at hr
    rw [chartRealMetric, realMetricPairing_apply, show S (I • T (U j)) = I • S (T (U j)) from rfl,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply, smul_smul, I_mul_I, neg_one_smul,
      metricMatrix_eval w e hz, mulVec_neg, dotProduct_neg, neg_im, mul_neg, hr, neg_zero]

/-- Expansion in any such orthonormal family and its rotations. -/
theorem IsPositiveForm.eq_sum_of_orthonormal_projection (hw : IsPositiveForm w)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (P : M)
    (hp : P ^ 2 = P) (ht : P.trace = (d : ℂ)) (U : Fin d → E)
    (hi : ∀ i, P *ᵥ S (U i) = S (U i))
    (hu : ∀ i j, chartRealMetric w e (T z) (U i) (U j) = if i = j then 1 else 0)
    (hj : ∀ i j, chartRealMetric w e (T z) (U i) (I • U j) = 0)
    (v : E) (hv : P *ᵥ S v = S v) :
    v = ∑ i, (chartRealMetric w e (T z) v (U i) • U i +
      chartRealMetric w e (T z) v (I • U i) • (I • U i)) := by
  let A := metricMatrix w e z
  let g := chartRealMetric w e (T z)
  let c := fun u p : E ↦ star (S u) ⬝ᵥ ((A + A) *ᵥ S p)
  have hy : S (T z) ∈ e.val.target := by rwa [ContinuousLinearEquiv.symm_apply_apply]
  have hc (u p : E) : (c u p).re = g p u ∧ (c u p).im = g p (I • u) := by
    unfold c g
    rw [chartRealMetric_symm w e hy p u, chartRealMetric_symm w e hy p (I • u)]
    simp only [add_mulVec, dotProduct_add, add_re, add_im, chartRealMetric,
      realMetricPairing_apply, ContinuousLinearEquiv.symm_apply_apply, metricMatrix_eval w e hz]
    rw [show S (I • u) = I • S u from rfl, star_smul, star_def, conj_I,
      mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, neg_mul,
      I_mul_I, neg_neg, one_smul, smul_eq_mul, I_mul_im, two_mul, two_mul]
    exact ⟨rfl,rfl⟩
  have horth (i j : Fin d) : c (U i) (U j) = if i = j then 1 else 0 := by
    apply Complex.ext
    · rw [(hc _ _).1, show g _ _ = _ from hu j i]
      by_cases h : i = j <;> simp [h, eq_comm]
    · rw [(hc _ _).2, show g _ _ = _ from hj j i]
      simp only [apply_ite Complex.im, one_im, zero_im, ite_self]
  have hA := hw.posDef e hz
  apply (S).injective
  rw [map_sum]
  refine (expand_columns (hA.add hA) hp ht (fun i ↦ S (U i)) hi horth (S v) hv).trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change c (U i) v • S (U i) = S (g v (U i) • U i + g v (I • U i) • (I • U i))
  rw [← (hc _ _).1, ← (hc _ _).2, map_add, map_smul, map_smul,
    show S (I • U i) = I • S (U i) from rfl,
    ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]

end LeanGeometry.Kahler
