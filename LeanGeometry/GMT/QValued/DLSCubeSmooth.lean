module

public import LeanGeometry.GMT.QValued.DLSCubeCluster

/-! # A Lipschitz assignment of local centers to nearby sheets -/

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
local notation "L" => dlsGapBound Q

theorem dlsGapBound_pos (Q : ℕ) : 0 < dlsGapBound Q := by unfold dlsGapBound; positivity

@[expose] def dlsSmoothCost (Q : ℕ) : ℝ :=
  1 + 2 * ((↑(Q*Q+1:ℕ):ℝ) * (32 + dlsGapBound Q)) * (2 * dlsGapBound Q + 8)

theorem dlsSmoothCost_pos (Q : ℕ) : 0 < dlsSmoothCost Q := by
  have := dlsGapBound_pos Q
  unfold dlsSmoothCost
  positivity

variable [NeZero Q]

@[expose] def dlsSmoothSheet (T : Sym E Q) (r : ℝ) (a : E) :=
  dlsMean (dlsWeights (dlsGapScore T r)) fun k => dlsCluster T a (dlsGapScale k * r)

omit [NeZero Q] in
private theorem near_cluster (hr : 0 < r) (ha : ∃ i, dist a (sheets T i) ≤ 4*r) (k : J) :
    dist (dlsCluster T a (dlsGapScale k * r)) a ≤ L * r := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨hk,hk'⟩ := dlsGapScale_bounds k
  exact (dlsCluster_near ⟨i,hi.trans (mul_le_mul_of_nonneg_right
    (show (4:ℝ) ≤ dlsGapScale k by linarith) hr.le)⟩).trans (mul_le_mul_of_nonneg_right hk' hr.le)

theorem dlsSmoothSheet_near (hr : 0 < r) (ha : ∃ i, dist a (sheets T i) ≤ 4*r) :
    dist (dlsSmoothSheet T r a) a ≤ dlsGapBound Q * r :=
  dlsMean_near (dlsWeights_nonneg (dlsGapScore_nonneg T r))
    (dlsWeights_sum (hr.trans_le (dlsGapScore_sum hr T))) fun k _ => near_cluster hr ha k

theorem dlsSmoothSheet_close (hr : 0 < r) (hs : 0 < s)
    (ha : ∃ i, dist a (sheets T i) ≤ 4*r) (hb : ∃ i, dist b (sheets S i) ≤ 4*s)
    (hab : dist a b ≤ 8*r) (ht : dist T S ≤ D) (hD : D ≤ r)
    (hrs : |r-s| ≤ D) (hsmall : dlsGapBound Q * D ≤ r) :
    dist (dlsSmoothSheet T r a) (dlsSmoothSheet S s b) ≤ dlsSmoothCost Q * D := by
  have hD₀ := dist_nonneg.trans ht
  have hL := dlsGapBound_pos Q
  let w := dlsGapScore T r
  let v := dlsGapScore S s
  have hw : r ≤ ∑ i, w i := dlsGapScore_sum hr T
  have hv : s ≤ ∑ i, v i := dlsGapScore_sum hs S
  let A := ∑ k, |dlsWeights w k - dlsWeights v k|
  let B := (↑(Q*Q+1:ℕ):ℝ) * (32 + L)
  have hA : r * A ≤ 2 * (B * D) := by
    refine (mul_le_mul_of_nonneg_right hw (show 0 ≤ A from Finset.sum_nonneg
      fun _ _ => abs_nonneg _)).trans ?_
    refine (dlsWeights_variation (hr.trans_le hw) (hs.trans_le hv)
      (dlsGapScore_nonneg S s)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    refine (Finset.sum_le_sum (fun k _ => dlsGapScore_lip k ht hrs)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  have hsr : s ≤ 2*r := by linarith [(abs_le.mp hrs).1]
  let M := (2*L+8)*r
  have h₁ (k : J) (_ : 0 < dlsWeights w k) :
      dist (dlsCluster T a (dlsGapScale k*r)) a ≤ M :=
    (near_cluster hr ha k).trans (mul_le_mul_of_nonneg_right (by linarith) hr.le)
  have h₂ (k : J) (_ : 0 < dlsWeights v k) :
      dist (dlsCluster S b (dlsGapScale k*s)) a ≤ M := by
    refine (dist_triangle _ b _).trans ((add_le_add (near_cluster hs hb k)
      ((dist_comm ..).le.trans hab)).trans ?_)
    unfold M
    linarith only [mul_le_mul_of_nonneg_left hsr hL.le]
  refine (dlsMean_compare (dlsWeights_nonneg (dlsGapScore_nonneg T r))
    (dlsWeights_sum (hr.trans_le hw)) (dlsWeights_nonneg (dlsGapScore_nonneg S s))
    (dlsWeights_sum (hs.trans_le hv)) hD₀ h₁ h₂
    (fun k hk _ => dlsCluster_gap hr ha (dlsWeights_support (hr.trans_le hw) hk)
      hab ht hD hrs hsmall)).trans ?_
  change D + A * M ≤ (1 + 2 * B * (2*L+8)) * D
  unfold M
  linarith only [mul_le_mul_of_nonneg_right hA (show 0 ≤ 2*L+8 by positivity)]

end LeanGeometry.QValued
