module

public import LeanGeometry.Analysis.PDE.HolderGraph
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Logarithms of positive Hölder densities

Represent pointwise multiplication by a bounded operator. Its exponential
acts by the scalar exponential. Local inversion at zero then gives the
strict Fréchet derivative of the logarithmic ratio in the graph norm.
-/

public section
namespace LeanGeometry.holderGraph
open Filter NormedSpace
open scoped Topology ENNReal
noncomputable section

variable {P Q : Type*} {a b : Q → P} {d : Q → ℝ}
local notation "G" => (holderGraph a b d)

private theorem mul_bound (u v : G) :
    ∃ w : G, (∀ p, w.val.1 p = u.val.1 p * v.val.1 p) ∧ ‖w‖ ≤ 2 * ‖u‖ * ‖v‖ := by
  have hu := (norm_le_iff u (norm_nonneg _)).mp le_rfl
  have hv := (norm_le_iff v (norm_nonneg _)).mp le_rfl
  let f := fun p ↦ u.val.1 p * v.val.1 p
  have h (p : P) : ‖f p‖ ≤ 2 * ‖u‖ * ‖v‖ := by
    unfold f
    rw [norm_mul]
    exact mul_le_mul ((hu.1 p).trans (by linarith [norm_nonneg u])) (hv.1 p) (norm_nonneg _)
      (by positivity)
  have hd (q : Q) : ‖(f (a q) - f (b q)) / d q‖ ≤ 2 * ‖u‖ * ‖v‖ := by
    rw [show (f (a q) - f (b q)) / d q =
        (u.val.1 (a q) - u.val.1 (b q)) / d q * v.val.1 (a q) +
          u.val.1 (b q) * ((v.val.1 (a q) - v.val.1 (b q)) / d q) by
          unfold f; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,mul_assoc,two_mul]
    exact add_le_add (mul_le_mul (hu.2 q) (hv.1 _) (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (hu.1 _) (hv.2 q) (norm_nonneg _) (norm_nonneg _))
  obtain ⟨w,hw⟩ := exists_of_bound (a := a) (b := b) (d := d) f h hd
  refine ⟨w,hw,(norm_le_iff w (by positivity)).mpr ?_⟩
  simp only [hw]
  exact ⟨h,hd⟩

private def prodVal (u v : G) := (mul_bound u v).choose

private theorem pv (u v : G) (p : P) :
    (prodVal u v).val.1 p = u.val.1 p * v.val.1 p := (mul_bound u v).choose_spec.1 p

private theorem val_add (u v : G) (p : P) :
    (u + v).val.1 p = u.val.1 p + v.val.1 p := rfl

private theorem val_smul (r : ℝ) (u : G) (p : P) :
    (r • u).val.1 p = r * u.val.1 p := rfl

private def productLinear : G →ₗ[ℝ] G →ₗ[ℝ] G :=
  LinearMap.mk₂ ℝ prodVal
    (fun _ _ _ ↦ ext fun p ↦ by rw [val_add,pv,pv,pv,val_add,add_mul])
    (fun _ _ _ ↦ ext fun p ↦ by rw [val_smul,pv,pv,val_smul,mul_assoc])
    (fun _ _ _ ↦ ext fun p ↦ by rw [val_add,pv,pv,pv,val_add,mul_add])
    (fun _ _ _ ↦ ext fun p ↦ by rw [val_smul,pv,pv,val_smul,mul_left_comm])

/-- Pointwise multiplication is bounded bilinear in the maximum graph norm. -/
def mulCLM : G →L[ℝ] G →L[ℝ] G :=
  productLinear.mkContinuous₂ 2 fun x y ↦ (mul_bound x y).choose_spec.2

theorem mulCLM_apply (u v : G) (p : P) :
    (mulCLM u v).val.1 p = u.val.1 p * v.val.1 p := pv u v p

private def evaluate (p : P) : G →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u : G ↦ u.val.1 p
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun u ↦ by
      rw [one_mul]
      exact ((norm_le_iff u (norm_nonneg _)).mp le_rfl).1 p

section Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem eval_exp (L : E →L[ℝ] ℝ) (A : E →L[ℝ] E)
    (r : ℝ) (h : ∀ w, L (A w) = r * L w) (v : E) :
    L (exp A v) = Real.exp r * L v := by
  let T : (E →L[ℝ] E) →L[ℝ] ℝ := L.comp (ContinuousLinearMap.apply ℝ E v)
  have hp (k : ℕ) : T (A ^ k) = r ^ k * L v := by
    induction k with
    | zero => rw [pow_zero,pow_zero,one_mul]; rfl
    | succ k ih =>
      rw [pow_succ',pow_succ',mul_assoc,← ih]
      exact h ((A ^ k) v)
  change T (exp A) = _
  rw [Real.exp_eq_exp_ℝ, exp_eq_tsum ℝ, T.map_tsum (expSeries_summable' _),
    exp_eq_tsum ℝ, ← tsum_mul_right]
  apply tsum_congr
  intro k
  rw [map_smul,hp,smul_eq_mul,smul_eq_mul,mul_assoc]

private theorem inverse_exp (M : E →L[ℝ] E →L[ℝ] E) (u : E) (D : E ≃L[ℝ] E)
    (hD : ∀ w, M w u = D w) :
    ∃ F : E → E, HasStrictFDerivAt F (D.symm : E →L[ℝ] E) u ∧
      ∀ᶠ v in 𝓝 u, exp (M (F v)) u = v := by
  let f := fun x ↦ exp (M x) u
  have h0 : f 0 = u := by simp [f]
  have hx : HasStrictFDerivAt exp (1 : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) (M 0) := by
    rw [map_zero]
    exact hasStrictFDerivAt_exp_zero
  have hd : HasStrictFDerivAt f (D : E →L[ℝ] E) 0 := by
    have hs := (ContinuousLinearMap.apply ℝ E u).hasStrictFDerivAt.comp (0 : E)
      (hx.comp 0 M.hasStrictFDerivAt)
    have he : (ContinuousLinearMap.apply ℝ E u).comp
        ((1 : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)).comp M) = (D : E →L[ℝ] E) :=
      ContinuousLinearMap.ext hD
    rwa [he] at hs
  refine ⟨hd.localInverse f D 0, ?_, ?_⟩
  · have h := hd.to_localInverse
    rwa [h0] at h
  · have h := hd.eventually_right_inverse
    rwa [h0] at h

private theorem inverse_ratio (M : E →L[ℝ] E →L[ℝ] E) (u : E) (D : E ≃L[ℝ] E)
    (hD : ∀ w, M w u = D w) (L : P → E →L[ℝ] ℝ)
    (hL : ∀ p w v, L p (M w v) = L p w * L p v) (hu : ∀ p, 0 < L p u) :
    ∃ F : E → E, HasStrictFDerivAt F (D.symm : E →L[ℝ] E) u ∧
      ∀ᶠ v in 𝓝 u, ∀ p, 0 < L p v ∧ L p (F v) = Real.log (L p v / L p u) := by
  obtain ⟨F,hF,he⟩ := inverse_exp M u D hD
  refine ⟨F,hF,?_⟩
  filter_upwards [he] with v hv
  intro p
  have hh := eval_exp (L p) (M (F v)) _ (hL p (F v)) u
  rw [hv] at hh
  rw [hh,mul_div_cancel_right₀ _ (hu p).ne',Real.log_exp]
  exact ⟨mul_pos (Real.exp_pos _) (hu p),rfl⟩

end Operator

private theorem exists_reciprocal {u : G} {c : ℝ} (hc : 0 < c)
    (hu : ∀ p, c ≤ u.val.1 p) :
    ∃ v : G, ∀ p, v.val.1 p = (u.val.1 p)⁻¹ := by
  have hp (p : P) := hc.trans_le (hu p)
  apply exists_of_bound (C := c⁻¹ + ‖u‖ / (c*c))
  · intro p
    rw [Real.norm_of_nonneg (inv_pos.mpr (hp p)).le]
    exact (inv_anti₀ hc (hu p)).trans (le_add_of_nonneg_right (by positivity))
  intro q
  have he : ((u.val.1 (a q))⁻¹ - (u.val.1 (b q))⁻¹) / d q =
      -((u.val.1 (a q) - u.val.1 (b q)) / d q) / (u.val.1 (a q) * u.val.1 (b q)) := by
    have ha := hp (a q)
    have hb := hp (b q)
    have hi (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) :
        (x⁻¹ - y⁻¹) / z = -((x-y) / z) / (x*y) := by
      rw [← neg_div, div_right_comm]
      congr 1
      field_simp
      ring
    exact hi _ _ _ ha hb
  rw [he, norm_div, norm_neg, Real.norm_of_nonneg (mul_pos (hp _) (hp _)).le]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  exact div_le_div₀ (norm_nonneg _) (((norm_le_iff u (norm_nonneg _)).mp le_rfl).2 q)
    (mul_pos hc hc) (mul_le_mul (hu _) (hu _) hc.le (hp _).le)

/-- In a neighborhood of any uniformly positive density the logarithmic
ratio is strictly Fréchet differentiable. Its derivative is the continuous
linear equivalence given by pointwise division by the base density. -/
theorem exists_strict_log_ratio (u : G) {c : ℝ} (hc : 0 < c) (hu : ∀ p, c ≤ u.val.1 p) :
    ∃ (F : G → G) (D : G ≃L[ℝ] G), HasStrictFDerivAt F (D : G →L[ℝ] G) u ∧
      (∀ w p, (D w).val.1 p = w.val.1 p / u.val.1 p) ∧
      ∀ᶠ v in 𝓝 u, ∀ p, 0 < v.val.1 p ∧ (F v).val.1 p = Real.log (v.val.1 p / u.val.1 p) := by
  obtain ⟨r,hr⟩ := exists_reciprocal hc hu
  have hp (p : P) := hc.trans_le (hu p)
  let D : G ≃L[ℝ] G :=
    { mulCLM u with
      invFun := mulCLM r
      left_inv := fun w ↦ ext fun p ↦ by
        change (mulCLM r (mulCLM u w)).val.1 p = _
        rw [mulCLM_apply, mulCLM_apply, hr, inv_mul_cancel_left₀ (hp p).ne']
      right_inv := fun w ↦ ext fun p ↦ by
        change (mulCLM u (mulCLM r w)).val.1 p = _
        rw [mulCLM_apply, mulCLM_apply, hr, mul_inv_cancel_left₀ (hp p).ne']
      continuous_invFun := (mulCLM r).continuous }
  have hD (w : G) : mulCLM w u = D w := by
    change mulCLM w u = mulCLM u w
    exact ext fun p ↦ by rw [mulCLM_apply, mulCLM_apply, mul_comm]
  obtain ⟨F,hF,he⟩ := inverse_ratio mulCLM u D hD evaluate
    (fun p w v ↦ mulCLM_apply w v p) hp
  refine ⟨F,D.symm,hF,?_,he⟩
  intro w p
  change (mulCLM r w).val.1 p = _
  rw [mulCLM_apply, hr, div_eq_mul_inv, mul_comm]

end
end LeanGeometry.holderGraph
