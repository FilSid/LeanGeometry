/-
Adapted by LeanGeometry from the statements and conventions of EllipticRegularityLean
by Scott Armstrong, Tuomo Kuusi and Amélie Loher, Apache-2.0.
Source 1e29da02bcc6e3c2359a5b8e0559e76d02ec4002. See docs/elliptic-integration.md
for the original paths, proof changes and compatibility limits.
-/
module

public import LeanGeometry.Compat.PDE.Coordinates
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-!
# Euclidean quantities on product coordinates

The definitions and statement shapes follow EllipticRegularityLean at 1e29da02,
PDEFoundation/Ambient/{EuclideanNorm,Basis}.
We prove the identities through the additive coordinate change to Euclidean space.
The inherited norm on `Vec` remains the supremum norm.
-/

@[expose] public section

namespace PDE

open WithLp

/-- Euclidean dot product, separate from the product norm. -/
def vecDot {d : ℕ} (x y : Vec d) : ℝ := ∑ i, x i * y i

/-- Squared Euclidean length of a coordinate vector. -/
def vecNormSq {d : ℕ} (x : Vec d) : ℝ := vecDot x x

/-- Euclidean length of a coordinate vector. -/
noncomputable def vecEuclideanNorm {d : ℕ} (x : Vec d) : ℝ := Real.sqrt (vecNormSq x)

/-- The standard coordinate vector. -/
def basisVec {d : ℕ} (i : Fin d) : Vec d := Pi.single i (1 : ℝ)

theorem vecNormSq_eq_sum_sq {d : ℕ} (x : Vec d) : vecNormSq x = ∑ i, x i ^ 2 := by
  simp only [vecNormSq, vecDot, sq]

theorem vecNormSq_nonneg {d : ℕ} (x : Vec d) : 0 ≤ vecNormSq x := by
  rw [vecNormSq_eq_sum_sq]
  exact Finset.sum_nonneg fun i _ => sq_nonneg (x i)

private theorem norm_toLp {d : ℕ} (x : Vec d) :
    ‖(toLp 2 x : EuclideanSpace ℝ (Fin d))‖ = vecEuclideanNorm x := by
  simp only [EuclideanSpace.norm_eq, vecEuclideanNorm, vecNormSq_eq_sum_sq,
    Real.norm_eq_abs, sq_abs]

private theorem inner_toLp {d : ℕ} (x y : Vec d) :
    inner ℝ (toLp 2 x : EuclideanSpace ℝ (Fin d)) (toLp 2 y) = vecDot x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, vecDot, mul_comm]

theorem vecEuclideanNorm_sq {d : ℕ} (x : Vec d) :
    vecEuclideanNorm x ^ 2 = vecNormSq x :=
  Real.sq_sqrt (vecNormSq_nonneg x)

theorem vecEuclideanNorm_nonneg {d : ℕ} (x : Vec d) :
    0 ≤ vecEuclideanNorm x := by
  rw [← norm_toLp]
  exact norm_nonneg _

theorem vecEuclideanNorm_eq_zero_iff {d : ℕ} {x : Vec d} :
    vecEuclideanNorm x = 0 ↔ x = 0 := by
  simp [← norm_toLp]

theorem vecEuclideanNorm_pos_iff {d : ℕ} {x : Vec d} :
    0 < vecEuclideanNorm x ↔ x ≠ 0 := by
  simp [← norm_toLp, norm_pos_iff]

theorem vecNormSq_eq_zero_iff {d : ℕ} {x : Vec d} :
    vecNormSq x = 0 ↔ x = 0 := by
  rw [← vecEuclideanNorm_sq, sq_eq_zero_iff, vecEuclideanNorm_eq_zero_iff]

theorem vecNormSq_eq_zero {d : ℕ} {x : Vec d} (h : vecNormSq x = 0) : x = 0 :=
  vecNormSq_eq_zero_iff.mp h

theorem vecEuclideanNorm_smul {d : ℕ} (c : ℝ) (x : Vec d) :
    vecEuclideanNorm (c • x) = |c| * vecEuclideanNorm x := by
  rw [← norm_toLp, toLp_smul, norm_smul, norm_toLp, Real.norm_eq_abs]

theorem vecNormSq_smul {d : ℕ} (c : ℝ) (x : Vec d) :
    vecNormSq (c • x) = c ^ 2 * vecNormSq x := by
  rw [← vecEuclideanNorm_sq, vecEuclideanNorm_smul, mul_pow, sq_abs, vecEuclideanNorm_sq]

theorem vecEuclideanNorm_neg {d : ℕ} (x : Vec d) :
    vecEuclideanNorm (-x) = vecEuclideanNorm x := by
  rw [← norm_toLp, toLp_neg, norm_neg, norm_toLp]

theorem vecNormSq_neg {d : ℕ} (x : Vec d) : vecNormSq (-x) = vecNormSq x := by
  rw [← vecEuclideanNorm_sq, vecEuclideanNorm_neg, vecEuclideanNorm_sq]

theorem vecEuclideanNorm_sub_comm {d : ℕ} (x y : Vec d) :
    vecEuclideanNorm (x - y) = vecEuclideanNorm (y - x) := by
  rw [← vecEuclideanNorm_neg, neg_sub]

theorem vecNormSq_sub_comm {d : ℕ} (x y : Vec d) :
    vecNormSq (x - y) = vecNormSq (y - x) := by
  rw [← vecNormSq_neg, neg_sub]

theorem vecEuclideanNorm_add_le {d : ℕ} (x y : Vec d) :
    vecEuclideanNorm (x + y) ≤ vecEuclideanNorm x + vecEuclideanNorm y := by
  simp only [← norm_toLp, toLp_add]
  exact norm_add_le _ _

theorem vecDot_comm {d : ℕ} (x y : Vec d) : vecDot x y = vecDot y x := by
  simpa only [inner_toLp] using real_inner_comm (toLp 2 y : EuclideanSpace ℝ (Fin d)) (toLp 2 x)

theorem vecNormSq_add_expand {d : ℕ} (x y : Vec d) :
    vecNormSq (x + y) = vecNormSq x + 2 * vecDot x y + vecNormSq y := by
  simpa only [← toLp_add, norm_toLp, vecEuclideanNorm_sq, inner_toLp] using
    norm_add_sq_real (toLp 2 x : EuclideanSpace ℝ (Fin d)) (toLp 2 y)

theorem abs_vecDot_le_vecEuclideanNorm_mul {d : ℕ} (x y : Vec d) :
    |vecDot x y| ≤ vecEuclideanNorm x * vecEuclideanNorm y := by
  simpa only [norm_toLp, inner_toLp] using
    abs_real_inner_le_norm (toLp 2 x : EuclideanSpace ℝ (Fin d)) (toLp 2 y)

theorem sq_vecDot_le_vecNormSq_mul_vecNormSq {d : ℕ} (x y : Vec d) :
    vecDot x y ^ 2 ≤ vecNormSq x * vecNormSq y := by
  simpa only [sq_abs, mul_pow, vecEuclideanNorm_sq] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_vecDot_le_vecEuclideanNorm_mul x y) 2

theorem abs_le_add_halves_of_sq_le_mul {u A B : ℝ}
    (huSq : u ^ 2 ≤ A * B) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    |u| ≤ A / 2 + B / 2 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  nlinarith [sq_nonneg (A - B)]

theorem abs_vecDot_le_add_halves_vecNormSq {d : ℕ} (x y : Vec d) :
    |vecDot x y| ≤ vecNormSq x / 2 + vecNormSq y / 2 := by
  apply (abs_vecDot_le_vecEuclideanNorm_mul x y).trans
  nlinarith [sq_nonneg (vecEuclideanNorm x - vecEuclideanNorm y), vecEuclideanNorm_sq x,
    vecEuclideanNorm_sq y]

theorem abs_mul_mul_vecDot_le_add_halves_mul_sq_vecNormSq
    {d : ℕ} (a b : ℝ) (x y : Vec d) :
    |a * b * vecDot x y| ≤ a ^ 2 * vecNormSq x / 2 + b ^ 2 * vecNormSq y / 2 := by
  have h : vecDot (a • x) (b • y) = a * b * vecDot x y := by
    simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_mul_mul_comm a b]
  simpa only [h, vecNormSq_smul] using abs_vecDot_le_add_halves_vecNormSq (a • x) (b • y)

theorem vecNormSq_add_le {d : ℕ} (x y : Vec d) :
    vecNormSq (x + y) ≤ 2 * (vecNormSq x + vecNormSq y) := by
  rw [vecNormSq_add_expand]
  linarith [(le_abs_self _).trans (abs_vecDot_le_add_halves_vecNormSq x y)]

theorem vecNormSq_sub_le {d : ℕ} (x y : Vec d) :
    vecNormSq (x - y) ≤ 2 * (vecNormSq x + vecNormSq y) := by
  simpa only [sub_eq_add_neg, vecNormSq_neg] using vecNormSq_add_le x (-y)

theorem vecNormSq_four_add_le {d : ℕ} (w x y z : Vec d) :
    vecNormSq (w + x + y + z) ≤ 4 * (vecNormSq w + vecNormSq x + vecNormSq y + vecNormSq z) := by
  rw [add_assoc (w + x)]
  linarith [vecNormSq_add_le (w + x) (y + z), vecNormSq_add_le w x, vecNormSq_add_le y z]

theorem vecNormSq_weighted_add_le {d : ℕ}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (v w : Vec d) :
    vecNormSq (a • v + b • w) ≤ a * vecNormSq v + b * vecNormSq w := by
  simp only [vecNormSq_eq_sum_sq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (v i - w i))
  linarith only [h, congrArg (fun c => c * (a * v i ^ 2 + b * w i ^ 2)) hab]

theorem abs_apply_le_vecEuclideanNorm {d : ℕ} (x : Vec d) (i : Fin d) :
    |x i| ≤ vecEuclideanNorm x := by
  simpa only [Real.norm_eq_abs, ofLp_toLp, norm_toLp] using
    PiLp.norm_apply_le (toLp 2 x : EuclideanSpace ℝ (Fin d)) i

theorem sq_apply_le_vecNormSq {d : ℕ} (x : Vec d) (i : Fin d) : x i ^ 2 ≤ vecNormSq x := by
  simpa only [sq_abs, vecEuclideanNorm_sq] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_vecEuclideanNorm x i) 2

theorem norm_le_vecEuclideanNorm {d : ℕ} (x : Vec d) : ‖x‖ ≤ vecEuclideanNorm x :=
  (pi_norm_le_iff_of_nonneg (vecEuclideanNorm_nonneg x)).mpr fun i =>
    (Real.norm_eq_abs _).le.trans (abs_apply_le_vecEuclideanNorm x i)

theorem vecNormSq_le_natCast_mul_norm_sq {d : ℕ} (x : Vec d) :
    vecNormSq x ≤ (d : ℝ) * ‖x‖ ^ 2 := by
  rw [vecNormSq_eq_sum_sq]
  have h (i : Fin d) : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem vecEuclideanNorm_le_sqrt_natCast_mul_norm {d : ℕ} (x : Vec d) :
    vecEuclideanNorm x ≤ Real.sqrt d * ‖x‖ := by
  simpa only [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg x),
    vecEuclideanNorm] using Real.sqrt_le_sqrt (vecNormSq_le_natCast_mul_norm_sq x)

@[simp]
theorem basisVec_apply {d : ℕ} (i j : Fin d) :
    basisVec i j = if j = i then 1 else 0 :=
  Pi.single_apply _ _ _

theorem vecDot_basisVec_left {d : ℕ} (i : Fin d) (x : Vec d) :
    vecDot (basisVec i) x = x i := by
  simp [vecDot]

theorem vecDot_basisVec_right {d : ℕ} (x : Vec d) (i : Fin d) :
    vecDot x (basisVec i) = x i := by
  rw [vecDot_comm, vecDot_basisVec_left]

theorem vecNormSq_basisVec {d : ℕ} (i : Fin d) : vecNormSq (basisVec i) = 1 := by
  simp [vecNormSq, vecDot_basisVec_left]

theorem vecEuclideanNorm_basisVec {d : ℕ} (i : Fin d) : vecEuclideanNorm (basisVec i) = 1 := by
  simp [vecEuclideanNorm, vecNormSq_basisVec]

theorem sum_smul_basisVec {d : ℕ} (x : Vec d) : ∑ i : Fin d, x i • basisVec i = x := by
  ext j
  simp

theorem vecEuclideanNorm_le_sum_abs {d : ℕ} (x : Vec d) :
    vecEuclideanNorm x ≤ ∑ i : Fin d, |x i| := by
  have h := norm_sum_le Finset.univ (fun i => (toLp 2 (x i • basisVec i) : EuclideanSpace ℝ (Fin d)))
  simpa only [← toLp_sum, sum_smul_basisVec, norm_toLp, vecEuclideanNorm_smul,
    vecEuclideanNorm_basisVec, mul_one] using h

end PDE
