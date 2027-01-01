module

public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Vanishing of the polydisc Cauchy integral at exterior points -/

namespace LeanGeometry

open MeasureTheory Metric Set

/-- The polydisc Cauchy integral vanishes if the pole lies outside the open polydisc
and no coordinate of the pole lies on the corresponding circle. -/
public theorem torusIntegral_prod_sub_inv_smul_eq_zero_of_notMem_pi_ball {n : ℕ}
    {c z : Fin n → ℂ} {R : Fin n → ℝ} {f : (Fin n → ℂ) → ℂ}
    (hR : ∀ i, 0 < R i)
    (hd : DifferentiableOn ℂ f (univ.pi fun i ↦ closedBall (c i) (R i)))
    (ha : ∀ i, dist (z i) (c i) ≠ R i)
    (ho : z ∉ univ.pi fun i ↦ ball (c i) (R i)) :
    (∯ w in T(c, R), (∏ i, (w i - z i))⁻¹ • f w) = 0 := by
  let y := fun i ↦ if dist (z i) (c i) < R i then z i else c i
  have hy : y ∈ univ.pi fun i ↦ ball (c i) (R i) := by
    intro i _
    dsimp only [y]
    split
    · exact mem_ball.mpr ‹_›
    · exact mem_ball_self (hR i)
  -- Moving an exterior coordinate to the center introduces a holomorphic factor.
  let a := fun (i : Fin n) (w : Fin n → ℂ) ↦
    if dist (z i) (c i) < R i then (1 : ℂ) else (w i - c i) * (w i - z i)⁻¹
  have had (i : Fin n) :
      DifferentiableOn ℂ (a i) (univ.pi fun j ↦ closedBall (c j) (R j)) := by
    by_cases hi : dist (z i) (c i) < R i
    · simp only [a, ite_eq_left hi]
      exact differentiableOn_const _
    simp only [a, ite_eq_right hi]
    refine DifferentiableOn.fun_mul (by fun_prop) (DifferentiableOn.fun_inv (by fun_prop) ?_)
    intro w hw
    refine sub_ne_zero.mpr fun he ↦ ha i (le_antisymm ?_ (not_lt.mp hi))
    rw [← he]
    exact hw i trivial
  let g := fun w ↦ (∏ i, a i w) • f w
  have hg : DifferentiableOn ℂ g (univ.pi fun i ↦ closedBall (c i) (R i)) := by
    refine DifferentiableOn.fun_smul ?_ hd
    intro w hw
    exact (HasFDerivWithinAt.finsetProd (u := Finset.univ) (g := a)
      (fun i _ ↦ (had i w hw).hasFDerivWithinAt)).differentiableWithinAt
  have hgy : g y = 0 := by
    obtain ⟨i, hi⟩ := not_forall.mp (mt mem_univ_pi.mpr ho)
    have hi' : ¬dist (z i) (c i) < R i := hi
    have hz : a i y = 0 := by simp [a, y, hi']
    unfold g
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, zero_smul]
  have hkernel (θ : Fin n → ℝ) :
      (∏ i, (torusMap c R θ i - y i))⁻¹ * (∏ i, a i (torusMap c R θ)) =
        (∏ i, (torusMap c R θ i - z i))⁻¹ := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : dist (z i) (c i) < R i
    · simp [a, y, hi]
    have hne : torusMap c R θ i - c i ≠ 0 := by
      rw [← norm_pos_iff, TauCeti.norm_torusMap_apply_sub_center θ i (hR i).le]
      exact hR i
    simp only [a, y, ite_eq_right hi, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  calc
    _ = ∯ w in T(c, R), (∏ i, (w i - y i))⁻¹ • g w := by
      unfold torusIntegral
      refine setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ ?_
      dsimp only [g]
      rw [← hkernel θ, mul_smul]
    _ = 0 := by rw [hg.torusIntegral_prod_sub_inv_smul hy, hgy, smul_zero]

end LeanGeometry
