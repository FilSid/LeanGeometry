module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.Normed.Group.Constructions

/-! # Dilation of centered coordinate moments -/

namespace LeanGeometry

/-- A dilation by a factor at least one increases the norm of the centered
moment vector by at least that factor. Each nonconstant coordinate is
homogeneous of positive degree. -/
public theorem mul_norm_sub_le_norm_sub_orbitMoments
    (I : Type*) [Fintype I] [DecidableEq I] {H : Type*} [Fintype H] {n : ℕ}
    (ρ : H → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :
    let F := fun (x : Fin n → ℂ) (a : I → Option (Fin n)) ↦
      ∑ g : H, ∏ i, (a i).elim 1 (ρ g x)
    ∀ r : ℝ, 1 ≤ r → ∀ x, r * ‖F x - F 0‖ ≤ ‖F (r • x) - F 0‖ := by
  intro F r hr x
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hnorm : ‖r • (F x - F 0)‖ = r * ‖F x - F 0‖ := by
    rw [norm_smul, Real.norm_of_nonneg hr₀]
  rw [← hnorm]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a ↦ ?_
  refine le_trans ?_ (norm_le_pi_norm (F (r • x) - F 0) a)
  simp only [Pi.smul_apply, Pi.sub_apply, norm_smul, Real.norm_of_nonneg hr₀]
  let d := fun i : I ↦ (a i).elim (0 : ℕ) (fun _ ↦ 1)
  have hs (s : ℝ) (y : Fin n → ℂ) :
      F (s • y) a = (s : ℂ) ^ (∑ i, d i) * F y a := by
    dsimp only [F]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Complex.coe_smul s y, map_smul]
    dsimp only [d]
    cases a i <;> simp only [Option.elim_none, Option.elim_some, pow_zero, pow_one,
      one_mul, Pi.smul_apply, smul_eq_mul]
  by_cases hd : ∑ i, d i = 0
  · have hx : F 0 a = F x a := by
      simpa only [zero_smul, hd, pow_zero, one_mul] using hs 0 x
    rw [hx, sub_self, norm_zero, mul_zero]
    exact norm_nonneg _
  have hzero : F 0 a = 0 := by
    simpa only [zero_smul, Complex.ofReal_zero, zero_pow hd, zero_mul] using hs 0 x
  rw [hzero, sub_zero, sub_zero, hs r x, norm_mul, norm_pow, Complex.norm_of_nonneg hr₀]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hr hd) (norm_nonneg _)

end LeanGeometry
