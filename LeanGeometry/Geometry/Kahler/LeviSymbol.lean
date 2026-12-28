module

public import LeanGeometry.Geometry.Kahler.LeviTrace
public import LeanGeometry.Geometry.Complex.RealModel
import Mathlib.Tactic.Ring

/-! # Principal symbol of the directional trace

The two real differentiations in a Levi direction contribute a pair
of squares. The finite directional formula applied to a rank-one
Hermitian matrix gives the inverse metric acting on the covector.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex
open scoped RealInnerProductSpace ComplexOrder

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "q" => euclideanModelEquiv n

private theorem rank_one_symbol (u w : V) :
    (star u ⬝ᵥ (vecMulVec w (star w) *ᵥ u)).re =
      ⟪q u, q w⟫ ^ 2 + ⟪I • q u, q w⟫ ^ 2 := by
  have he : vecMulVec w (star w) *ᵥ u = (star w ⬝ᵥ u) • w := by
    rw [vecMulVec_mulVec]
    ext i
    exact mul_comm _ _
  have hr (x y : E) : ⟪x,y⟫ = (inner ℂ x y).re := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [he,dotProduct_smul,smul_eq_mul,hr,hr,inner_smul_left,starRingEnd_apply,
    EuclideanSpace.inner_eq_star_dotProduct]
  change ((star w ⬝ᵥ u) * (star u ⬝ᵥ w)).re =
    (w ⬝ᵥ star u).re ^ 2 + (star I * (w ⬝ᵥ star u)).re ^ 2
  rw [dotProduct_comm w, Matrix.star_dotProduct w u, Complex.star_def,
    conj_I, neg_mul, neg_re, I_mul_re, mul_re, conj_re, conj_im]
  ring

/-- Strict ellipticity is independent of the signs of the individual
coefficients of the directional decomposition. -/
theorem levi_symbol_pos {A : M} (ha : A.PosDef) (v : ι → V) (c : ι → ℝ)
    (ht : ∀ B : M, B.IsHermitian →
      (∑ i, c i * (star (v i) ⬝ᵥ (B *ᵥ v i)).re) = (A * B).trace.re)
    {ξ : E} (hξ : ξ ≠ 0) :
    0 < ∑ i, c i * (⟪q (v i), ξ⟫ ^ 2 + ⟪I • q (v i), ξ⟫ ^ 2) := by
  obtain ⟨w,rfl⟩ := (q).surjective ξ
  have hw : w ≠ 0 := fun h ↦ hξ (h ▸ (q).map_zero)
  have h := ht (vecMulVec w (star w)) (posSemidef_vecMulVec_self_star w).isHermitian
  simp_rw [rank_one_symbol] at h
  rw [h,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  exact (Complex.pos_iff.mp (ha.dotProduct_mulVec_pos hw)).1

end LeanGeometry.Kahler
