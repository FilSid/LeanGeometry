module

public import LeanGeometry.GMT.QValued.DLSCubeGap
public import LeanGeometry.GMT.QValued.DLSCubeNormalize

/-! # Stability of cluster means at a radius in a gap -/

public section
noncomputable section
namespace LeanGeometry.QValued
open Set Metric
open scoped NNReal
attribute [local instance] matchingMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type*} [Fintype I] {Q : ℕ} {r s D R : ℝ}

variable {T S : Sym E Q} {a b : E}
local notation "J" => Fin (Q*Q+1)

private def mask (T : Sym E Q) (a : E) (R : ℝ) (i : Fin Q) : ℝ :=
  if dist a (sheets T i) ≤ R then 1 else 0

omit [NormedSpace ℝ E] in
private theorem mask_nn (T : Sym E Q) (a : E) (R : ℝ) (i : Fin Q) : 0 ≤ mask T a R i := by
  unfold mask
  split <;> norm_num

def dlsCluster (T : Sym E Q) (a : E) (R : ℝ) :=
  dlsMean (dlsWeights (mask T a R)) (sheets T)

omit [NormedSpace ℝ E] in
private theorem mask_pos (h : ∃ i, dist a (sheets T i) ≤ R) :
    0 < ∑ i, mask T a R i := by
  obtain ⟨i,hi⟩ := h
  exact lt_of_lt_of_le (by simp only [mask,ite_eq_left hi,zero_lt_one] : 0 < mask T a R i)
    (Finset.single_le_sum (fun j _ => mask_nn T a R j) (Finset.mem_univ i))

theorem dlsCluster_near (h : ∃ i, dist a (sheets T i) ≤ R) :
    dist (dlsCluster T a R) a ≤ R := by
  apply dlsMean_near (dlsWeights_nonneg (mask_nn T a R)) (dlsWeights_sum (mask_pos h))
  intro i hi
  have hh := dlsWeights_support (mask_pos h) hi
  rw [dist_comm]
  by_contra hn
  simp [mask,hn] at hh

private theorem cluster_compare {U : ℝ} (p : Equiv.Perm (Fin Q))
    (h : ∃ i, dist a (sheets T i) ≤ R)
    (hp : ∀ i, dist (sheets T i) (sheets S (p i)) ≤ D)
    (he : ∀ i, dist a (sheets T i) ≤ R ↔ dist b (sheets S (p i)) ≤ U) :
    dist (dlsCluster T a R) (dlsCluster S b U) ≤ D := by
  have hw : mask S b U ∘ p = mask T a R := by
    funext i
    simp only [Function.comp_apply,mask,he i]
  have hw' : dlsWeights (mask S b U) ∘ p = dlsWeights (mask T a R) := by
    rw [← hw]
    funext i
    simp only [dlsWeights,Function.comp_apply,Equiv.sum_comp p (mask S b U)]
  have he' : dlsCluster S b U = dlsMean (dlsWeights (mask T a R)) (sheets S ∘ p) := by
    rw [← hw']
    exact (Equiv.sum_comp p (fun i => dlsWeights (mask S b U) i • sheets S i)).symm
  let w := dlsWeights (mask T a R)
  rw [he',dist_eq_norm]
  change ‖(∑ i, w i • sheets T i) - ∑ i, w i • sheets S (p i)‖ ≤ D
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, w i * D := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : 0 ≤ w i := dlsWeights_nonneg (mask_nn T a R) i
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg hi,← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (hp i) hi
    _ = D := by rw [← Finset.sum_mul,show ∑ i, w i = 1 from dlsWeights_sum (mask_pos h),one_mul]

variable [NeZero Q]

theorem dlsCluster_gap {k : J} (hr : 0 < r)
    (ha : ∃ i, dist a (sheets T i) ≤ 4*r)
    (hg : 0 < dlsGapScore T r k) (hab : dist a b ≤ 8*r)
    (ht : dist T S ≤ D) (hD : D ≤ r) (hs : |r-s| ≤ D) (hsmall : dlsGapBound Q * D ≤ r) :
    dist (dlsCluster T a (dlsGapScale k * r)) (dlsCluster S b (dlsGapScale k * s)) ≤ D := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨p,hp⟩ := dls_match_sheets T S
  obtain ⟨hk,hk'⟩ := dlsGapScale_bounds k
  have hD₀ := dist_nonneg.trans ht
  refine cluster_compare p ⟨i,hi.trans (mul_le_mul_of_nonneg_right (by linarith) hr.le)⟩
    (fun j => (hp j).trans ht) ?_
  intro j
  have h₁ := dist_triangle a (sheets T i) (sheets T j)
  have h₂ := dist_triangle (sheets T i) a (sheets T j)
  have h₃ := dist_triangle4 b a (sheets T j) (sheets S (p j))
  have h₄ := dist_triangle4 a b (sheets S (p j)) (sheets T j)
  rw [dist_comm (sheets T i) a] at h₂
  rw [dist_comm b a] at h₃
  rw [dist_comm (sheets S (p j))] at h₄
  have hm := (hp j).trans ht
  have hkr := (mul_le_mul_of_nonneg_right hk' hD₀).trans hsmall
  have hk₀ : 0 ≤ dlsGapScale k := by linarith
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp hs).1 hk₀
  have hv := mul_le_mul_of_nonneg_left (abs_le.mp hs).2 hk₀
  rcases lt_abs.mp (dlsGapScore_avoids hg i j) with hg'|hg'
  · exact iff_of_false (by linarith) (by linarith)
  · exact iff_of_true (by linarith) (by linarith)

end LeanGeometry.QValued
