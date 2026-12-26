/-
Adapted by LeanGeometry from the statements and conventions of EllipticRegularityLean
by Scott Armstrong, Tuomo Kuusi and Amélie Loher, Apache-2.0.
Source 1e29da02bcc6e3c2359a5b8e0559e76d02ec4002. See docs/elliptic-integration.md
for the original paths, proof changes and compatibility limits.
-/
module

public import LeanGeometry.Analysis.PDE.Euclidean

/-!
# Supremum and Euclidean norms in product coordinates

For every dimension, the product norm is bounded by the Euclidean length.
In the reverse direction the factor `Real.sqrt d` is sharp on the all-ones vector.
-/

@[expose] public section

namespace PDE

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

end PDE
