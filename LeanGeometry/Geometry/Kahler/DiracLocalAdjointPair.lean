module

public import LeanGeometry.Geometry.Kahler.DiracLocalAdjointIBP
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Weighted exterior pairing and the codifferential

The zero-order contribution from differentiating the exterior metric contracts
a symmetric pair of Chern indices against antisymmetric contractions. This
cancellation gives the local weighted divergence expression for the adjoint.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex Filter MeasureTheory LeanGeometry.Exterior
open scoped ContDiff Matrix.Norms.Elementwise ComplexConjugate Topology Manifold

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "W" => (Finset (Fin n) → ℂ)
variable {z : Fin n → ℂ} {u v : (Fin n → ℂ) → (Finset (Fin n) → ℂ)}
    {L : (Fin n → ℂ) → ℝ}

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] {w : ↥(closedForms n X)}

/-- Density times the Hermitian pairing on polyvectors, conjugate-linear on the left. -/
@[expose] noncomputable def polyPair (G : V → M n) (L : V → ℝ) (u v : V → W) (z : V) : ℂ :=
  (Real.exp (L z) : ℂ) * (star (u z) ⬝ᵥ (lift (G z) *ᵥ v z))

/-- Weighted energy pairing on the full antiholomorphic derivative. -/
@[expose] noncomputable def polyBarPair (G : V → M n) (L : V → ℝ) (u v : V → W) (z : V) : ℂ :=
  (Real.exp (L z) : ℂ) * ∑ i, star (wirtingerBar u z (Pi.single i 1)) ⬝ᵥ
    (lift (G z) *ᵥ raisedBar G i v z)

/-- Applying the induced exterior metric preserves local smoothness. -/
theorem smooth_lift_mulVec {G : V → M n} (hG : ContDiffAt ℝ ∞ G z) (hv : ContDiffAt ℝ ∞ v z) :
    ContDiffAt ℝ ∞ (fun y ↦ lift (G y) *ᵥ v y) z := by
  have h := (contDiff_lift n).contDiffAt.comp z hG
  refine contDiffAt_pi.mpr fun J ↦ ?_
  simp only [mulVec, dotProduct]
  exact ContDiffAt.sum fun I _ ↦
    (contDiffAt_pi.mp (contDiffAt_pi.mp h J) I).mul (contDiffAt_pi.mp hv I)

theorem polyPair_smooth {G : V → M n} (hG : ContDiffAt ℝ ∞ G z)
    (hL : ContDiffAt ℝ ∞ L z) (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) :
    ContDiffAt ℝ ∞ (polyPair G L u v) z := by
  exact (ofRealCLM.contDiff.contDiffAt.comp z hL.exp).mul
    (smooth_star_dotProduct hu (smooth_lift_mulVec hG hv))

theorem IsPositiveForm.polyBarPair_smooth (hw : IsPositiveForm w)
    (e : Chart n X) (hz : z ∈ e.val.target) (hL : ContDiffAt ℝ ∞ L z)
    (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) :
    ContDiffAt ℝ ∞ (polyBarPair (metricMatrix w e) L u v) z := by
  refine (ofRealCLM.contDiff.contDiffAt.comp z hL.exp).mul (ContDiffAt.sum fun i _ ↦
    smooth_star_dotProduct ?_ (smooth_lift_mulVec (metricMatrix_smooth w e hz)
      (hw.raisedBar_smooth e hz hv i)))
  have hd := hu.fderiv_right (m := ∞) (by simp)
  exact ((hd.clm_apply contDiffAt_const).add
    ((hd.clm_apply contDiffAt_const).const_smul I)).const_smul (2 : ℂ)⁻¹

theorem polyPair_star {G : V → M n} (hG : (G z).IsHermitian) (L : V → ℝ) (u v : V → W) :
    star (polyPair G L u v z) = polyPair G L v u z := by
  have hh : (lift (G z)).IsHermitian := by
    rw [Matrix.IsHermitian, ← lift_conjTranspose, hG.eq]
  rw [polyPair, polyPair, star_mul', hh.star_dotProduct_mulVec_comm,
    Complex.star_def, Complex.conj_ofReal]

theorem polyDolbeault_eq_zero_of_notMem_tsupport (G : V → M n) (hz : z ∉ tsupport u) :
    polyDolbeault G u z = 0 := by
  simp only [polyDolbeault, raisedBar, wirtingerBar, fderiv_of_notMem_tsupport ℝ hz,
    _root_.zero_apply, smul_zero, add_zero, Finset.sum_const_zero, mulVec_zero]

theorem polyCodifferential_eq_zero_of_notMem_tsupport (L : V → ℝ) (hz : z ∉ tsupport u) :
    polyCodifferential L u z = 0 := by
  simp only [polyCodifferential, weightedPartial, wirtinger, fderiv_of_notMem_tsupport ℝ hz,
    _root_.zero_apply, smul_zero, sub_zero, add_zero, Finset.sum_const_zero, mulVec_zero,
    image_eq_zero_of_notMem_tsupport hz, neg_zero]

theorem polyDirac_eq_zero_of_notMem_tsupport (G : V → M n) (L : V → ℝ) (hz : z ∉ tsupport u) :
    polyDirac G L u z = 0 := by
  rw [polyDirac, polyDolbeault_eq_zero_of_notMem_tsupport G hz,
    polyCodifferential_eq_zero_of_notMem_tsupport L hz, add_zero]

theorem tsupport_polyDirac_subset (G : V → M n) (L : V → ℝ) (u : V → W) :
    tsupport (polyDirac G L u) ⊆ tsupport u :=
  closure_minimal (Function.support_subset_iff'.mpr fun _ hz ↦
    polyDirac_eq_zero_of_notMem_tsupport G L hz) (isClosed_tsupport u)

private theorem create_pair (G : M n) (i : Fin n) (x y : W) :
    star (create i *ᵥ x) ⬝ᵥ (lift G *ᵥ y) =
      ∑ j, star (star (G i j) • x) ⬝ᵥ (lift G *ᵥ (annihilate j *ᵥ y)) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← annihilate,
    annihilate_mul_lift, sum_mulVec, dotProduct_sum]
  simp only [smul_mulVec, star_smul, star_star, smul_dotProduct, dotProduct_smul, mulVec_mulVec]

/-- Pairing the Dolbeault differential undoes the raising of its derivative index. -/
theorem IsPositiveForm.polyDolbeault_pair (hw : IsPositiveForm w)
    (e : Chart n X) (hz : z ∈ e.val.target) (u v : V → W) :
    let G := metricMatrix w e
    star (polyDolbeault G u z) ⬝ᵥ (lift (G z) *ᵥ v z) =
      ∑ i, star (wirtingerBar u z (Pi.single i 1)) ⬝ᵥ
        (lift (G z) *ᵥ (annihilate i *ᵥ v z)) := by
  intro G
  have hh (i j : Fin n) : star (G z i j) = G z j i :=
    (metricMatrix_isHermitian w e hz).apply j i
  simp only [polyDolbeault, star_sum, sum_dotProduct, create_pair, hh]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← sum_dotProduct, ← star_sum, hw.metric_raisedBar e hz]

private theorem contract_symmetric (B : Fin n → M n) (hB : ∀ i j k, B i k j = B j k i) :
    (∑ i, infinitesimal (B i) * annihilate i) = 0 := by
  have hzero (k : Fin n) :
      (∑ i, ∑ j, B i k j • (create k * (annihilate j * annihilate i))) = 0 := by
    let T := ∑ i, ∑ j, B i k j • (create k * (annihilate j * annihilate i))
    have hT : T = -T := by
      unfold T
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hB i, eq_neg_of_add_eq_zero_left (annihilate_annihilate_add j i),
        Matrix.mul_neg, smul_neg]
    refine Matrix.ext fun I J ↦ add_self_eq_zero.mp ?_
    exact congrArg (fun X : Spin n ↦ X I J) (eq_neg_iff_add_eq_zero.mp hT)
  simp only [infinitesimal_apply, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun k _ ↦ hzero k

private theorem weightedPartial_const_mulVec (L : V → ℝ) (i : Fin n)
    (A : Spin n) (hu : DifferentiableAt ℝ u z) :
    weightedPartial L i (fun y ↦ A *ᵥ u y) z = A *ᵥ weightedPartial L i u z := by
  have h (x : V) : wirtinger (fun y ↦ A *ᵥ u y) z x = A *ᵥ wirtinger u z x :=
    wirtinger_comp_clm A.mulVecLin.toContinuousLinearMap hu x
  rw [weightedPartial, weightedPartial, h, mulVec_add, mulVec_smul]

/-- The metric times the codifferential is a negative weighted divergence. -/
theorem IsPositiveForm.lift_polyCodifferential (hw : IsPositiveForm w)
    (e : Chart n X) (hz : z ∈ e.val.target) (L : V → ℝ) (hv : DifferentiableAt ℝ v z) :
    let G := metricMatrix w e
    lift (G z) *ᵥ polyCodifferential L v z =
      -(∑ i, weightedPartial L i (fun y ↦ lift (G y) *ᵥ (annihilate i *ᵥ v y)) z) := by
  intro G
  have hG : DifferentiableAt ℝ (fun y ↦ lift (G y)) z :=
    ((contDiff_lift n).contDiffAt.comp z (metricMatrix_smooth w e hz)).differentiableAt (by simp)
  have h (i : Fin n) : weightedPartial L i (fun y ↦ lift (G y) *ᵥ (annihilate i *ᵥ v y)) z =
      lift (G z) *ᵥ ((infinitesimal (chernSymbol w e z i) * annihilate i) *ᵥ v z) +
      lift (G z) *ᵥ (annihilate i *ᵥ weightedPartial L i v z) := by
    have hd : DifferentiableAt ℝ (fun y ↦ annihilate i *ᵥ v y) z :=
      ((annihilate i).mulVecLin.toContinuousLinearMap.restrictScalars ℝ).differentiableAt.comp z hv
    rw [weightedPartial_mulVec L i hG hd, hw.wirtinger_lift_metricMatrix e hz,
      weightedPartial_const_mulVec L i _ hv, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc, mulVec_mulVec]
  have hB (i j k : Fin n) : chernSymbol w e z i k j = chernSymbol w e z j k i := by
    simp only [chernSymbol, Matrix.mul_apply, metricMatrix_wirtinger_symm w e hz i j]
  simp only [h, Finset.sum_add_distrib, ← mulVec_sum, ← sum_mulVec,
    contract_symmetric (chernSymbol w e z) hB, zero_mulVec, mulVec_zero, zero_add,
    polyCodifferential, mulVec_neg]

end LeanGeometry.Kahler
