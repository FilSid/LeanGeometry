module

public import LeanGeometry.GMT.QValued.DLSVariationCompact
public import LeanGeometry.GMT.QValued.DLSApproxDiffChainRule
public import LeanGeometry.GMT.QValued.DLSVariationMin
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith

/-! # Maps induced on unordered tuples and growth bounds in DLS (3.4) -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

private theorem labels_map {P : Sym (Source n) Q} {u : Fin Q → Source n}
    (hu : (List.ofFn u : Multiset (Source n)) = P.val) (ψ : Source n → Source n) :
    (List.ofFn (fun i => ψ (u i)) : Multiset (Source n)) = (P.map ψ).val := by
  change _ = Multiset.map ψ P.val
  rw [← hu,List.ofFn_comp',Multiset.map_coe]

/-- A Lipschitz function on the target acts on tuples with the same
Lipschitz constant in the matching metric. -/
theorem dls_lipschitz_sym_map {ψ : Source n → Source n} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) :
    LipschitzWith K (fun P : Sym (Source n) Q => P.map ψ) := by
  apply LipschitzWith.of_dist_le_mul
  intro P W
  obtain ⟨p,hp⟩ := matchingDist_attained P W
  have he : (List.ofFn (sheets W ∘ p) : Multiset (Source n)) = W.val :=
    (Multiset.coe_eq_coe.mpr (Equiv.Perm.ofFn_comp_perm p _)).trans (ofFn_sheets W)
  refine (matchingDist_le_pairingCost _ _ (labels_map (ofFn_sheets P) ψ)
    (labels_map he ψ)).trans ?_
  change _ ≤ K * matchingDist P W
  rw [pairingCost_eq,hp,← Real.sqrt_sq K.coe_nonneg,← Real.sqrt_mul (sq_nonneg _),
    Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_pow]
  exact pow_le_pow_left₀ dist_nonneg (hψ.dist_le_mul _ _) _

theorem dls_norm_sheet_le (P : Sym (Source n) Q) (i : Fin Q) :
    ‖sheets P i‖ ≤ dist P (Sym.replicate Q 0) := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  have he : unorderedTuple (sheets P) = P := Subtype.ext (ofFn_sheets _)
  have h := dls_matching_zero_sq (sheets P)
  rw [he] at h
  exact (Finset.single_le_sum (f := fun j => ‖sheets P j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq h.symm

private theorem spatial_lip {ψ : Source m → Source n → Source n} {C : ℝ≥0}
    (hψ : ∀ u, LipschitzWith (C * (1 + ‖u‖₊)) (fun x => ψ x u))
    (P : Sym (Source n) Q) :
    LipschitzWith (((Real.sqrt Q).toNNReal * C) *
      (1 + nndist P (Sym.replicate Q 0))) (fun x => P.map (ψ x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  refine (matchingDist_le_pairingCost _ _ (labels_map (ofFn_sheets P) (ψ x))
    (labels_map (ofFn_sheets P) (ψ y))).trans ?_
  let Z := Sym.replicate Q (0 : Source n)
  let B := C * (1 + dist P Z) * dist x y
  have hB : 0 ≤ B := by unfold B; positivity
  rw [pairingCost_eq]
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum (g := fun _ => B ^ 2)
    (fun i _ => ?_))).trans_eq ?_
  swap
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,NNReal.coe_mul,
      Real.coe_toNNReal _ (Real.sqrt_nonneg _),NNReal.coe_add,NNReal.coe_one,coe_nndist]
    rw [Real.sqrt_mul (Nat.cast_nonneg Q),Real.sqrt_sq hB]
    simp only [B,Z,mul_assoc]
  apply pow_le_pow_left₀ dist_nonneg
  refine ((hψ (sheets P i)).dist_le_mul x y).trans ?_
  simp only [B,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_one,coe_nnNorm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_right (dls_norm_sheet_le P i) _) C.coe_nonneg) dist_nonneg

/-- Spatial dependence may have linear growth in the target variable. -/
theorem MemMetricSobolev.map_of_growth {p : ℝ≥0∞} {ψ : Source m → Source n → Source n}
    {K C : ℝ≥0} (hb : IsBounded (Ω : Set (Source m))) (hf : MemMetricSobolev Ω p f)
    (hK : ∀ x, LipschitzWith K (ψ x))
    (hC : ∀ u, LipschitzWith (C * (1 + ‖u‖₊)) (fun x => ψ x u)) :
    MemMetricSobolev Ω p (fun x => (f x).map (ψ x)) :=
  hf.moving_target (R := fun x P => P.map (ψ x)) hb
    (fun x => dls_lipschitz_sym_map (hK x)) (Sym.replicate Q 0) (spatial_lip hC)

end LeanGeometry.QValued
