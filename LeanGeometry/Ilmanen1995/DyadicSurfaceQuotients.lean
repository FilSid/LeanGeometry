module

public import LeanGeometry.Ilmanen1995.MixedSurfaceDifferences
import all LeanGeometry.Ilmanen1995.MixedSurfaceDifferences
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Limits of dyadic quotients under second difference control -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff NNReal Topology

namespace SurfaceSchauder

variable {X : Type} {F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private noncomputable def step (n : ℕ) : ℝ := (1/2 : ℝ)^n

private theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

private theorem step_le (n : ℕ) : step n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private theorem step_succ (n : ℕ) : step (n+1) = step n / 2 := by
  rw [step,step,pow_succ]; ring

private theorem step_limit : Tendsto step atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem step_geometric (n : ℕ) (a : ℝ) :
    (step n)^a = ((1/2:ℝ)^a)^n := by
  rw [step,← Real.rpow_natCast_mul (by norm_num),mul_comm,
    Real.rpow_mul_natCast (by norm_num)]

private noncomputable def scaleQuotient (f : X → F) (x v : X) (n : ℕ) :=
  (step n)⁻¹ • (f (x + step n • v) - f x)

variable {f : X → F} {x v w : X} {a B : ℝ}

private theorem quotient_step (n : ℕ)
    (h : ‖mixed [step (n+1) • v,step (n+1) • v] f x‖ ≤
      B * (step n)^(1+a)) :
    dist (scaleQuotient f x v n) (scaleQuotient f x v (n+1)) ≤ B*((1/2 : ℝ)^a)^n := by
  have hp := step_pos n
  have he : scaleQuotient f x v n - scaleQuotient f x v (n+1) =
      (step n)⁻¹ • mixed [step (n+1) • v,step (n+1) • v] f x := by
    simp only [scaleQuotient,mixed,fwdDiff,id_eq,add_assoc,← add_smul,step_succ,add_halves]
    rw [inv_div,div_eq_mul_inv, mul_smul]
    module
  rw [dist_eq_norm,he,norm_smul,Real.norm_of_nonneg (by positivity),← step_geometric]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (step n)⁻¹)).trans_eq ?_
  rw [Real.rpow_add hp,Real.rpow_one]
  field_simp

private theorem quotient_limit [CompleteSpace F] (ha : 0 < a)
    (h : ∀ᶠ n in atTop, ‖mixed [step (n+1) • v,step (n+1) • v] f x‖ ≤
      B * (step n)^(1+a)) :
    ∃ y : F, Tendsto (scaleQuotient f x v) atTop (𝓝 y) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  apply cauchySeq_tendsto_of_complete
  rw [← cauchySeq_shift N]
  refine cauchySeq_of_le_geometric ((1/2:ℝ)^a) (B * ((1/2:ℝ)^a)^N)
    (Real.rpow_lt_one (by norm_num) (by norm_num) ha) ?_
  intro n
  rw [Nat.add_right_comm n 1 N,mul_assoc,← pow_add,Nat.add_comm N n]
  exact quotient_step _ (hN _ (Nat.le_add_left _ _))

private theorem quotient_remainder (ha : 0 < a)
    (h : ∀ n, ‖mixed [step (n+1) • v,step (n+1) • v] f x‖ ≤ B * (step n)^(1+a))
    {y : F} (hy : Tendsto (scaleQuotient f x v) atTop (𝓝 y)) :
    ‖f (x+v) - f x - y‖ ≤ B / (1 - (1/2:ℝ)^a) := by
  have hb := dist_le_of_le_geometric_of_tendsto₀ ((1/2:ℝ)^a) B
    (Real.rpow_lt_one (by norm_num) (by norm_num) ha) (fun n ↦ quotient_step n (h n)) hy
  simpa [dist_eq_norm,scaleQuotient,step] using hb

private theorem quotient_tendsto (hf : DifferentiableAt ℝ f x) (v : X) :
    Tendsto (scaleQuotient f x v) atTop (𝓝 (fderiv ℝ f x v)) := by
  have h : Tendsto (fun n ↦ ‖(step n)⁻¹‖) atTop atTop := by
    simp_rw [fun n ↦ Real.norm_of_nonneg (inv_pos.mpr (step_pos n)).le]
    exact (tendsto_nhdsWithin_iff.mpr ⟨step_limit,Eventually.of_forall step_pos⟩ :
        Tendsto step atTop (𝓝[>] 0)).inv_tendsto_nhdsGT_zero
  unfold scaleQuotient
  simpa only [inv_inv] using hf.hasFDerivAt.lim v (c := fun n ↦ (step n)⁻¹) h

private def SecondBound (f : X → F) (x : X) (a C R : ℝ) : Prop :=
  ∀ r ∈ Ioc (0:ℝ) R, ∀ u v : X, ‖u‖ ≤ r → ‖v‖ ≤ r →
    ‖mixed [u,v] f x‖ ≤ C * r^(1+a)

variable {C R s : ℝ}

omit [NormedSpace ℝ F] in
private theorem SecondBound.scaled (hf : SecondBound f x a C R) {n : ℕ}
    (hs : 0 < s) (hr : step n * s ≤ R)
    (hv : ‖v‖ ≤ s) (hw : ‖w‖ ≤ s) :
    ‖mixed [step n • v,step n • w] f x‖ ≤ C * s^(1+a) * (step n)^(1+a) := by
  have hp := step_pos n
  rw [mul_assoc,← Real.mul_rpow hs.le hp.le, mul_comm s]
  exact hf _ ⟨mul_pos hp hs,hr⟩ _ _ (by
    rw [norm_smul,Real.norm_of_nonneg hp.le]; gcongr) (by
    rw [norm_smul,Real.norm_of_nonneg hp.le]; gcongr)

omit [NormedSpace ℝ F] in
private theorem SecondBound.diagonal (hf : SecondBound f x a C R) {n : ℕ}
    (hs : 0 < s) (hr : step n * s ≤ R) (hv : ‖v‖ ≤ s) :
    ‖mixed [step (n+1) • v,step (n+1) • v] f x‖ ≤ C*s^(1+a)*(step n)^(1+a) := by
  have h : ‖(1/2:ℝ) • v‖ ≤ s := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith [norm_nonneg v]
  simpa only [smul_smul,mul_one_div,step_succ] using hf.scaled hs hr h h

private theorem SecondBound.additive (hf : SecondBound f x a C R)
    (ha : 0 < a) (hR : 0 < R)
    {D : X → F} (hD : ∀ v, Tendsto (scaleQuotient f x v) atTop (𝓝 (D v))) (v w : X) :
    D (v+w) = D v + D w := by
  let s := ‖v‖ + ‖w‖ + 1
  have hs : 0 < s := by unfold s; positivity
  have he := ((hD (v+w)).sub ((hD v).add (hD w))).norm
  have hb : Tendsto (fun n ↦ C*s^(1+a)*(step n)^a) atTop (𝓝 0) := by
    simpa [Real.zero_rpow ha.ne'] using
      (step_limit.rpow_const (Or.inr ha.le)).const_mul (C*s^(1+a))
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto he hb ?_))
  filter_upwards [(step_limit.mul_const s).eventually (gt_mem_nhds (by rwa [zero_mul] :
    0*s < R))] with n hn
  have hp := step_pos n
  have h := hf.scaled hs (le_of_lt hn)
    (show ‖v‖ ≤ s by unfold s; linarith [norm_nonneg w])
    (show ‖w‖ ≤ s by unfold s; linarith [norm_nonneg v])
  have he' : scaleQuotient f x (v+w) n - (scaleQuotient f x v n + scaleQuotient f x w n) =
      (step n)⁻¹ • mixed [step n • v,step n • w] f x := by
    simp only [scaleQuotient,smul_add,mixed,fwdDiff,id_eq,add_assoc]
    module
  rw [he',norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (step n)⁻¹)).trans_eq ?_
  rw [Real.rpow_add hp,Real.rpow_one]
  field_simp

private theorem SecondBound.exists_additive [CompleteSpace F] (hf : SecondBound f x a C R)
    (ha : 0 < a) (hR : 0 < R) :
    ∃ D : X →+ F, ∀ v, Tendsto (scaleQuotient f x v) atTop (𝓝 (D v)) := by
  have hd (v : X) : ∃ y, Tendsto (scaleQuotient f x v) atTop (𝓝 y) := by
    let s := ‖v‖ + 1
    have hs : 0 < s := by unfold s; positivity
    apply quotient_limit (B := C*s^(1+a)) ha
    filter_upwards [(step_limit.mul_const s).eventually (gt_mem_nhds (by rwa [zero_mul] :
      0*s < R))] with n hn
    exact hf.diagonal hs (le_of_lt hn) (by unfold s; linarith)
  choose D hD using hd
  have he := hf.additive ha hR hD
  have hz : D 0 = 0 := by
    simpa using (he 0 0).symm
  exact ⟨⟨⟨D,hz⟩,he⟩,hD⟩

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
