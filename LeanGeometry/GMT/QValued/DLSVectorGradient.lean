module

public import LeanGeometry.GMT.QValued.DLSLipschitzTest
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! # Euclidean Sobolev maps and scalar Lipschitz tests

For DLS Theorem 2.4 we work with the vector-valued weak derivative in
each coordinate direction. Its norm gives the sharp common majorant for
all scalar 1-Lipschitz tests. We first recover the bound for distances
from the linear functionals on the closed unit ball of the dual.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter TauCeti Set Bornology Metric
open scoped NNReal ENNReal RealInnerProductSpace

variable {m N : ℕ} {Ω : Opens (Source m)} {p : ℝ≥0∞}
  {u : Source m → Source N} {G : Fin m → Source m → Source N}

/-- The columns of the classical weak gradient of an ℝᴺ-valued Sobolev map.
The exponent is specified separately from the requirement p ≥ 1. -/
@[expose] def DLSVectorGradient (Ω : Opens (Source m)) (p : ℝ≥0∞)
    (u : Source m → Source N) (G : Fin m → Source m → Source N) : Prop :=
  MemLp u p (volume.restrict (Ω : Set (Source m))) ∧ ∀ j,
    MemLp (G j) p (volume.restrict (Ω : Set (Source m))) ∧
    HasWeakLineDerivOn volume Ω u (G j) (EuclideanSpace.single j 1)

local notation "μ" => volume.restrict (Ω : Set (Source m))

theorem DLSVectorGradient.ae_eq {F : Fin m → Source m → Source N}
    (hg : DLSVectorGradient Ω p u G) (hf : DLSVectorGradient Ω p u F) (j : Fin m) :
    G j =ᵐ[μ] F j := (hg.2 j).2.ae_eq (hf.2 j).2

/-- Coordinate weak derivatives assemble into the vector derivative. -/
theorem dls_vectorGradient_of_coordinates (hp : 1 ≤ p)
    (h : ∀ i, MemLp (fun x => u x i) p μ ∧ ∀ j,
      MemLp (fun x => G j x i) p μ ∧
      IsWeakPartial Ω (fun x => u x i) (fun x => G j x i) j) :
    DLSVectorGradient Ω p u G := by
  refine ⟨MemLp.of_eval_piLp fun i => (h i).1,fun j =>
    ⟨MemLp.of_eval_piLp fun i => ((h i).2 j).1,?_⟩⟩
  let e := EuclideanSpace.basisFun (Fin N) ℝ
  have hs (z : Source N) : ∑ i, z i • e i = z := e.sum_repr z
  have hw := HasWeakLineDerivOn.sum
    (w := fun i x => u x i • e i) (w' := fun i x => G j x i • e i)
    Finset.univ fun i _ =>
      (((h i).2 j).2.line hp (h i).1 ((h i).2 j).1).clm_comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (e i))
  simpa only [hs] using hw

/-- A real linear functional with norm at most one attains the norm of
a given vector, also in dimension zero. -/
theorem dls_norm_witness (z : Source N) :
    ∃ a : closedBall (0 : Source N) 1, ⟪(a : Source N),z⟫ = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨⟨0,by simp⟩,by simp [hz]⟩
  have hn := norm_ne_zero_iff.mpr hz
  refine ⟨⟨‖z‖⁻¹ • z,?_⟩,?_⟩
  · rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg
      (by positivity),inv_mul_cancel₀ hn]
  · change ⟪‖z‖⁻¹ • z,z⟫ = _
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,← mul_assoc,inv_mul_cancel₀ hn,one_mul]

/-- Evaluation on a unit vector is a real Sobolev map. -/
theorem DLSVectorGradient.inner (hu : DLSVectorGradient Ω p u G)
    (a : closedBall (0 : Source N) 1) :
    DLSScalarBound Ω p (fun x => ⟪(a : Source N),u x⟫) (fun j x => ‖G j x‖) := by
  let L := innerSL ℝ (a : Source N)
  refine ⟨L.lipschitzWith.comp_memLp (map_zero L) hu.1,fun j => ?_⟩
  refine ⟨_,L.lipschitzWith.comp_memLp (map_zero L) (hu.2 j).1,
    dls_partial_of_line ((hu.2 j).2.clm_comp L),?_⟩
  have ha : ‖(a : Source N)‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using a.property
  filter_upwards with x
  exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)

/-- The Euclidean distance to a fixed point has coordinate derivative
bounded by the norm of the corresponding vector derivative. -/
theorem DLSVectorGradient.dist (hu : DLSVectorGradient Ω p u G)
    (hb : IsBounded (Ω : Set (Source m))) (hp : 1 ≤ p) (z : Source N) :
    DLSScalarBound Ω p (fun x => dist (u x) z) (fun j x => ‖G j x‖) := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let v (x : Source m) := u x - z
  have hv : DLSVectorGradient Ω p v G := by
    refine ⟨hu.1.sub (memLp_const z),fun j => ⟨(hu.2 j).1,?_⟩⟩
    exact (((hu.2 j).2.sub (hasWeakLineDerivOn_const z))).congr_ae_deriv
      (Eventually.of_forall fun x => sub_zero (G j x))
  let B := closedBall (0 : Source N) 1
  let : Nonempty B := ⟨⟨0,by simp [B]⟩⟩
  let T := denseSeq B
  have hT : DenseRange T := denseRange_denseSeq _
  let A (i : ℕ) (x : Source m) := ⟪(T i : Source N),v x⟫
  have hle (a : closedBall (0 : Source N) 1) (x : Source m) : |⟪(a : Source N),v x⟫| ≤ ‖v x‖ := by
    have ha : ‖(a : Source N)‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using a.property
    exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)
  have hl (x : Source m) : IsGLB (range fun i => A i x) (-‖v x‖) := by
    constructor
    · exact forall_mem_range.mpr fun i => (abs_le.mp (hle (T i) x)).1
    · intro c hc
      obtain ⟨a,ha⟩ := dls_norm_witness (-v x)
      have hcx : c ≤ ⟪(a : Source N),v x⟫ := hT.induction_on
        (p := fun t => c ≤ ⟪(t : Source N),v x⟫) a
        (isClosed_le continuous_const (continuous_subtype_val.inner continuous_const))
        (fun i => hc (mem_range_self i))
      rw [inner_neg_right,norm_neg] at ha
      linarith
  have hn := dls_scalarBound_of_inf (a := A) (v := fun x => -‖v x‖) hb hp
    (fun j => (hu.2 j).1.norm) (fun i => hv.inner (T i)) hv.1.norm
    (fun _ => by simp) (fun x => (le_abs_self _).trans (hle (T 0) x)) hl
  simpa only [zero_add,neg_one_mul,neg_neg,abs_neg,abs_one,one_mul,v,dist_eq_norm] using
    hn.affine hp hb 0 (-1)

/-- The sharp Euclidean scalar chain inequality, with no smoothness
assumption on the test function. -/
theorem DLSVectorGradient.lipschitz_test (hu : DLSVectorGradient Ω p u G)
    (hb : IsBounded (Ω : Set (Source m))) (hp : 1 ≤ p)
    {K : ℝ≥0} {φ : Source N → ℝ} (hφ : LipschitzWith K φ) :
    DLSScalarBound Ω p (fun x => φ (u x)) (fun j x => K * ‖G j x‖) :=
  dls_lipschitz_of_distance_bounds hb hp (fun j => (hu.2 j).1.norm)
    (f := u) (denseSeq (Source N)) (denseRange_denseSeq _) (fun _ => hu.dist hb hp _) hφ

end LeanGeometry.QValued
