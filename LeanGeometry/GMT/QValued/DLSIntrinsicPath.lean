module

public import LeanGeometry.GMT.QValued.DLSIntrinsicCenter

/-!
# Intrinsic Lipschitz interpolation in the space of unordered tuples

The two inputs are moved to their common smoothed configuration over
the two halves of the unit time interval. The path is constant outside.
Its speed is bounded by a constant times the matching distance, and
the Lipschitz bound in the two endpoints is uniform in time.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open Set Metric
open scoped NNReal
attribute [local instance] matchingMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : ℕ} {A B T S : Sym E Q} {a b : E} {D r s t : ℝ}
variable [NeZero Q]

/-- A binary interpolation using only the sheets, with no choice of
ordering and no bi-Lipschitz embedding into a Euclidean space. -/
def dlsIntrinsicPath (t : ℝ) (A B : Sym E Q) :=
  if t ≤ 1/2 then dlsCenterPath A (dist A B) (max (2*t) 0) A
  else dlsCenterPath A (dist A B) (max (2*(1-t)) 0) B

theorem dlsIntrinsicPath_start (ht : t ≤ 0) (A B : Sym E Q) :
    dlsIntrinsicPath t A B = A := by
  rw [dlsIntrinsicPath,ite_eq_left (by linarith),max_eq_right (by linarith),
    dlsCenterPath_start]

theorem dlsIntrinsicPath_end (ht : 1 ≤ t) (A B : Sym E Q) :
    dlsIntrinsicPath t A B = B := by
  rw [dlsIntrinsicPath,ite_eq_right (by linarith),max_eq_right (by linarith),
    dlsCenterPath_start]

private theorem right_branch (ht : 1/2 ≤ t) (A B : Sym E Q) :
    dlsIntrinsicPath t A B = dlsCenterPath A (dist A B) (max (2*(1-t)) 0) B := by
  rcases ht.eq_or_lt with he|he
  · rw [← he,dlsIntrinsicPath,ite_eq_left le_rfl]
    norm_num
    exact dlsCenterPath_meet _ _
  rw [dlsIntrinsicPath,ite_eq_right he.not_ge]

theorem dlsIntrinsicPath_space (t : ℝ) (A B T S : Sym E Q) :
    dist (dlsIntrinsicPath t A B) (dlsIntrinsicPath t T S) ≤
      dlsCenterCost Q * (dist A T + dist B S) := by
  have hr : |dist A B - dist T S| ≤ dist A T + dist B S := by
    have h := dist_triangle4 A T S B
    have h' := dist_triangle4 T A B S
    rw [dist_comm S B] at h
    rw [dist_comm T A] at h'
    rw [abs_le]
    constructor <;> linarith
  have hD : dist A T ≤ dist A T + dist B S := le_add_of_nonneg_right dist_nonneg
  rcases le_total t (1/2) with ht | ht
  · rw [dlsIntrinsicPath,dlsIntrinsicPath,ite_eq_left ht,ite_eq_left ht]
    apply dlsCenterPath_space _ _ _ hD hD hr
    · exact ⟨le_max_right ..,max_le (by linarith) zero_le_one⟩
    · rw [dist_self]; exact dist_nonneg
    · rw [dist_self]; exact dist_nonneg
  rw [right_branch ht,right_branch ht]
  exact dlsCenterPath_space ⟨le_max_right ..,max_le (by linarith) zero_le_one⟩
    (dist_comm B A).le (dist_comm S T).le (le_add_of_nonneg_left dist_nonneg) hD hr

private theorem left_speed (hs : s ≤ 1/2) (ht : t ≤ 1/2) (A B : Sym E Q) :
    dist (dlsIntrinsicPath s A B) (dlsIntrinsicPath t A B) ≤
      2 * dlsCenterCost Q * |s-t| * dist A B := by
  rw [dlsIntrinsicPath,dlsIntrinsicPath,ite_eq_left hs,ite_eq_left ht]
  have h : dist A A ≤ dist A B := by rw [dist_self]; exact dist_nonneg
  refine (dlsCenterPath_time h _ _).trans ?_
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  rw [mul_comm 2 (dlsCenterCost Q : ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
  refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]

private theorem right_speed (hs : 1/2 ≤ s) (ht : 1/2 ≤ t) (A B : Sym E Q) :
    dist (dlsIntrinsicPath s A B) (dlsIntrinsicPath t A B) ≤
      2 * dlsCenterCost Q * |s-t| * dist A B := by
  rw [right_branch hs,right_branch ht]
  refine (dlsCenterPath_time (dist_comm B A).le _ _).trans ?_
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  rw [mul_comm 2 (dlsCenterCost Q : ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
  refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),sub_sub_sub_cancel_left,
    abs_sub_comm]

theorem dlsIntrinsicPath_time (s t : ℝ) (A B : Sym E Q) :
    dist (dlsIntrinsicPath s A B) (dlsIntrinsicPath t A B) ≤
      2 * dlsCenterCost Q * |s-t| * dist A B := by
  wlog h : s ≤ t generalizing s t
  · rw [dist_comm,abs_sub_comm]
    exact this t s (le_of_not_ge h)
  rcases le_total t (1/2) with ht | ht
  · exact left_speed (h.trans ht) ht A B
  rcases le_total (1/2) s with hs | hs
  · exact right_speed hs ht A B
  refine (dist_triangle _ (dlsIntrinsicPath (1/2) A B) _).trans
    ((add_le_add (left_speed hs le_rfl A B) (right_speed le_rfl ht A B)).trans_eq ?_)
  rw [abs_of_nonpos (sub_nonpos.mpr hs),abs_of_nonpos (sub_nonpos.mpr ht),
    abs_of_nonpos (sub_nonpos.mpr h)]
  ring

theorem dlsIntrinsicPath_diagonal (t : ℝ) (A : Sym E Q) :
    dlsIntrinsicPath t A A = A := by
  have h := dlsIntrinsicPath_time t 0 A A
  rw [dlsIntrinsicPath_start le_rfl,dist_self,mul_zero] at h
  exact dist_eq_zero.mp (le_antisymm h dist_nonneg)

end LeanGeometry.QValued
