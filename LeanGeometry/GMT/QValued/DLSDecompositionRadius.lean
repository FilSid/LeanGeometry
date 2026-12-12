module

public import LeanGeometry.GMT.QValued.HirschDLSSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A separated center for the decomposition of Q-valued maps

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
§3.2.2, p. 37. The proof of Proposition 3.6 needs a positive margin below
one quarter of the separation. The weak inequalities (3.12)–(3.13) alone
give no such margin. We retain the strict estimates from the clustering
argument. This step concerns configurations only and uses no maximum principle.
-/

public section
noncomputable section
namespace LeanGeometry.QValued

/-- The coefficient α(Q) in the proof of DLS Proposition 3.6. -/
@[expose] def dlsDecompositionConstant (Q : ℕ) : ℝ :=
  (1 / 8) * (((1 / 8 : ℝ) / 3) ^ (3 ^ Q))

theorem dlsDecompositionConstant_pos (Q : ℕ) : 0 < dlsDecompositionConstant Q := by
  unfold dlsDecompositionConstant
  positivity

private theorem double_square_bound (Q : ℕ) : 2 * (Q * Q) + 1 ≤ 3 ^ Q := by
  induction Q with
  | zero => norm_num
  | succ Q ih =>
    rw [pow_succ]
    exact le_trans (by nlinarith [Nat.le_mul_self Q]) (Nat.mul_le_mul_right 3 ih)

/-- The clustering bound has room to halve the scale while retaining
twice the coefficient from (3.12). This gives the errata's smaller
radius without changing the initial condition in Proposition 3.6. -/
theorem dls_double_separation_constant_le (Q : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hε' : 2 * ε < 1) :
    2 * (ε / 3) ^ (3 ^ Q) ≤ hirschClusterConstant Q (ε / 2) := by
  have hpow : (2 : ℝ) * 4 ^ (Q * Q) ≤ 2 ^ (3 ^ Q) := by
    calc
      _ = (2 : ℝ) ^ (2 * (Q * Q) + 1) := by
        rw [pow_succ, pow_mul (2 : ℝ) 2 (Q * Q), show (2 : ℝ) ^ 2 = 4 by norm_num,
          mul_comm]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (double_square_bound Q)
  apply (mul_le_mul_iff_right₀ (show 0 < (4 : ℝ) ^ (Q * Q) by positivity)).mp
  calc
    _ = (2 * 4 ^ (Q * Q)) * (ε / 3) ^ (3 ^ Q) := by ring
    _ ≤ 2 ^ (3 ^ Q) * (ε / 3) ^ (3 ^ Q) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (2 * ε / 3) ^ (3 ^ Q) := by rw [← mul_pow, mul_div_assoc]
    _ ≤ hirschClusterConstant Q (2 * ε) :=
      dls_separation_constant_le Q (by positivity) hε'
    _ ≤ 4 ^ (Q * Q) * hirschClusterConstant Q (ε / 2) := by
      unfold hirschClusterConstant
      rw [← mul_div_assoc, ← mul_pow]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [mul_min_of_nonneg _ _ (by norm_num)]
      apply le_min
      · exact (min_le_left _ _).trans (by norm_num)
      · exact (min_le_right _ _).trans_eq (by ring)

variable {E : Type*} [NormedAddCommGroup E] {Q : ℕ}

/-- Move the center of a closed ball around a noncollapsed configuration
so that the new radius is strictly below ε times the new separation.
The center and radius are uniform over all points of the original ball. -/
theorem dls_decomposition_radius_of_scale {ε : ℝ} (hε : 0 < ε) (hε' : 2 * ε < 1)
    (T : Sym E Q) (hfinite : dlsSeparation T < ⊤) :
    ∃ (S : Sym E Q) (r : ℝ), 0 < r ∧ r < ε * hirschSeparation S ∧
      ∀ A : Sym E Q, matchingDist A T ≤ ε * ((ε / 3) ^ (3 ^ Q)) * Metric.diam {x | x ∈ T} →
        matchingDist A S ≤ r := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := (dlsSeparation_lt_top_iff T).mp hfinite
  have hbd : Bornology.IsBounded {x | x ∈ T} :=
    T.val.toFinset.finite_toSet.isBounded.subset (fun _ hx => Multiset.mem_toFinset.mpr hx)
  have hd : 0 < Metric.diam {x | x ∈ T} :=
    (dist_pos.mpr hab).trans_le (Metric.dist_le_diam_of_mem hbd ha hb)
  obtain ⟨S, _, hnear, hsep⟩ :=
    hirsch_b4_explicit Q (ε := ε / 2) (by positivity) E T hd
  have hβ := (mul_le_mul_of_nonneg_right (dls_double_separation_constant_le Q hε hε')
    hd.le).trans_lt hsep
  have hpos : 0 < hirschSeparation S := lt_trans (by positivity) hβ
  refine ⟨S, ε * ((ε / 3) ^ (3 ^ Q)) * Metric.diam {x | x ∈ T} + (ε / 2) * hirschSeparation S,
    by positivity, ?_, ?_⟩
  · linarith only [mul_lt_mul_of_pos_left hβ hε]
  · intro A hA
    exact (matchingDist_triangle A T S).trans (add_le_add hA hnear.le)

/-- At ε = 1/8 we attain the original α(Q) and the stricter radius
required in §2.1 of the DLS errata. -/
theorem dls_decomposition_radius_eighth (T : Sym E Q) (hfinite : dlsSeparation T < ⊤) :
    ∃ (S : Sym E Q) (r : ℝ), 0 < r ∧ 8 * r < hirschSeparation S ∧
      ∀ A : Sym E Q, matchingDist A T ≤ dlsDecompositionConstant Q * Metric.diam {x | x ∈ T} →
        matchingDist A S ≤ r := by
  obtain ⟨S, r, hr, hsep, hball⟩ :=
    dls_decomposition_radius_of_scale (ε := 1 / 8) (by norm_num) (by norm_num) T hfinite
  exact ⟨S, r, hr, by linarith only [hsep], hball⟩

/-- Geometric step of DLS Proposition 3.6, with the paper's α(Q) and
strict margin δ = s(S)/4 − r > 0. -/
theorem dls_decomposition_radius (T : Sym E Q) (hfinite : dlsSeparation T < ⊤) :
    ∃ (S : Sym E Q) (r : ℝ), 0 < r ∧ 4 * r < hirschSeparation S ∧
      ∀ A : Sym E Q, matchingDist A T ≤ dlsDecompositionConstant Q * Metric.diam {x | x ∈ T} →
        matchingDist A S ≤ r := by
  obtain ⟨S, r, hr, hsep, hball⟩ := dls_decomposition_radius_eighth T hfinite
  exact ⟨S, r, hr, by linarith only [hr, hsep], hball⟩

end LeanGeometry.QValued
