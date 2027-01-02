module

public import LeanGeometry.Ilmanen1995.ImmersedSliceWinding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Chords between points projecting to one ray on a thin spherical band -/

namespace LeanGeometry.Ilmanen1995

open Function Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Submodule ℝ E} {x y : E} {s d α : ℝ}

/-- Two points of one spherical level projecting to the same ray lie
close to each other. Their chord is nearly normal to the reference plane. -/
public theorem ray_chord_bounds (e : P ≃ₗᵢ[ℝ] ℂ)
    (hs : 0 < s) (hd : d ≤ s / 8)
    (hx : ‖x‖ = s) (hy : ‖y‖ = s)
    (hnx : ‖Pᗮ.starProjection x‖ ≤ d) (hny : ‖Pᗮ.starProjection y‖ ≤ d)
    (hrx : (‖sliceProjection e x‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) = sliceProjection e x)
    (hry : (‖sliceProjection e y‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) = sliceProjection e y) :
    ‖x - y‖ ≤ 4 * d ∧ 3 / 4 * ‖x - y‖ ≤ ‖Pᗮ.starProjection (x - y)‖ := by
  let Z := sliceProjection e
  let N := Pᗮ.starProjection
  have hnorm (z : E) : ‖Z z‖ = ‖P.starProjection z‖ :=
    e.norm_map (P.orthogonalProjectionOnto z)
  have hsplit (z : E) : ‖Z z‖ ^ 2 + ‖N z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [hnorm]
    exact (Submodule.norm_sq_eq_add_norm_sq_projection z P).symm
  have hsum (z : E) : ‖z‖ ≤ ‖Z z‖ + ‖N z‖ := by
    rw [hnorm]
    have he : P.starProjection z + N z = z := by
      unfold N
      rw [Submodule.starProjection_orthogonal_val, add_sub_cancel]
    exact (congrArg norm he.symm).le.trans (norm_add_le _ _)
  have hr : ‖Z (x - y)‖ = |‖Z x‖ - ‖Z y‖| := by
    have he : Z (x - y) = ((‖Z x‖ : ℂ) - ‖Z y‖) * Complex.exp ((α : ℂ) * Complex.I) := by
      rw [map_sub, sub_mul, show (‖Z x‖ : ℂ) * _ = Z x from hrx,
        show (‖Z y‖ : ℂ) * _ = Z y from hry]
    rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have he : ‖Z (x - y)‖ * (‖Z x‖ + ‖Z y‖) =
      |‖N y‖ - ‖N x‖| * (‖N y‖ + ‖N x‖) := by
    rw [hr, ← abs_of_nonneg (add_nonneg (norm_nonneg (Z x)) (norm_nonneg (Z y))),
      ← abs_of_nonneg (add_nonneg (norm_nonneg (N y)) (norm_nonneg (N x))),
      ← abs_mul, ← abs_mul]
    congr 1
    linarith only [hsplit x, hsplit y, congrArg (· ^ 2) hx, congrArg (· ^ 2) hy]
  change ‖N x‖ ≤ d at hnx
  change ‖N y‖ ≤ d at hny
  have hzp : s ≤ ‖Z x‖ + ‖Z y‖ := by linarith only [hsum x, hsum y, hx, hy, hnx, hny, hs, hd]
  have hnp : ‖N y‖ + ‖N x‖ ≤ s / 4 := by linarith
  have hzn : ‖Z (x - y)‖ ≤ 1 / 4 * ‖N (x - y)‖ := by
    apply le_of_mul_le_mul_right _ hs
    have hn : |‖N y‖ - ‖N x‖| ≤ ‖N (x - y)‖ := by
      rw [abs_sub_comm, map_sub]
      exact abs_norm_sub_norm_le _ _
    have hb := mul_le_mul hn hnp (by positivity) (norm_nonneg _)
    linarith only [he, hb, mul_le_mul_of_nonneg_left hzp (norm_nonneg (Z (x - y)))]
  have hn : ‖N (x - y)‖ ≤ 2 * d := by
    rw [map_sub]
    linarith only [norm_sub_le (N x) (N y), hnx, hny]
  change _ ∧ _ ≤ ‖N (x - y)‖
  constructor <;> linarith only [hzn, hn, hsum (x - y), norm_nonneg (N (x - y))]

end LeanGeometry.Ilmanen1995
