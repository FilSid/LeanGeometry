module

public import LeanGeometry.Ilmanen1995.MixedSurfaceDifferences
import all LeanGeometry.Ilmanen1995.MixedSurfaceDifferences
import all LeanGeometry.Ilmanen1995.DyadicSurfaceQuotients
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Differentiating mixed third-difference estimates -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff NNReal Topology

namespace SurfaceSchauder

variable {X : Type} {F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : X → F} {x p u v w : X} {C R r a : ℝ}

omit [NormedSpace ℝ X] [NormedSpace ℝ F] in
private theorem increment_bound (g : X → F) (n : ℕ)
    (h : ∀ i : ℕ, i < n → ‖mixed [u] g (x + i • u)‖ ≤ C) :
    ‖g (x + n • u) - g x‖ ≤ (n:ℝ)*C := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hb := h n (by simp)
    have ha := ih (fun i hi ↦ h i (by omega))
    rw [succ_nsmul,← add_assoc,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_ * C)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (g (x+n • u)) _).trans (add_le_add hb ha)

private theorem step_count (n : ℕ) : ((2^n:ℕ) : ℝ) * step n = 1 := by
  rw [step,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
  norm_num

omit [NormedSpace ℝ F] in
private theorem long_increment (n : ℕ)
    (hr : 0 < r) (hu : ‖u‖ ≤ r) (hw : ‖w‖ ≤ r)
    (hf : ∀ y, ‖y-x‖ ≤ r → ∀ u z, ‖u‖ ≤ step n*r → ‖z‖ ≤ step n*r →
      ‖mixed [u,z,z] f y‖ ≤ C*(step n*r)^(2+a)) :
    let z := step (n+1) • w
    ‖mixed [u,z,z] f x‖ ≤ C*r^(2+a)*(step n)^(1+a) := by
  intro z
  let u' := step n • u
  have hp := step_pos n
  have hu' : ‖u'‖ ≤ step n*r := by
    rw [show u' = step n • u from rfl,norm_smul,Real.norm_of_nonneg hp.le]; gcongr
  have hz : ‖z‖ ≤ step n*r := by
    rw [show z = step (n+1) • w from rfl,norm_smul,Real.norm_of_nonneg (step_pos _).le,step_succ]
    gcongr; linarith
  have he : (2^n:ℕ) • u' = u := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,show u' = step n • u from rfl,smul_smul,step_count,one_smul]
  have h (i : ℕ) (hi : i < 2^n) : ‖x + i • u' - x‖ ≤ r := by
    rw [add_sub_cancel_left]
    exact norm_nsmul_le.trans
      ((mul_le_mul (Nat.cast_le.mpr hi.le) hu' (norm_nonneg _) (by positivity)).trans_eq (by
        rw [← mul_assoc,step_count,one_mul]))
  have hh := increment_bound (x := x) (u := u') (mixed [z,z] f) (2^n)
    (fun i hi ↦ hf _ (h i hi) u' z hu' hz)
  rw [he] at hh
  refine hh.trans_eq ?_
  rw [Real.mul_rpow hp.le hr.le,
    show step n ^ (2+a) = step n * step n ^ (1+a) by
      rw [show (2:ℝ)+a=1+(1+a) by ring,Real.rpow_add hp,Real.rpow_one]]
  calc
    _ = ((2^n:ℕ):ℝ) * step n * (C*r^(2+a)*(step n)^(1+a)) := by ring
    _ = _ := by rw [step_count,one_mul]

omit [NormedSpace ℝ X] [NormedSpace ℝ F] in
private theorem four_diff (f : X → F) (x u v z : X) :
    mixed [z,z] (mixed [u,v] f) x = mixed [u,z,z] f (x+v) - mixed [u,z,z] f x := by
  simp only [mixed,id_eq,fwdDiff,add_left_comm,add_comm]
  abel

omit [NormedSpace ℝ F] in
private theorem diagonal_second (hr : 0 < r) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r)
    (hf : ∀ y, ‖y-x‖ ≤ 2*r → ∀ s ∈ Ioc (0:ℝ) r, ∀ l : List X,
      l.length = 3 → (∀ z ∈ l, ‖z‖ ≤ s) → ‖mixed l f y‖ ≤ C*s^(2+a)) (n : ℕ) :
    ‖mixed [step (n+1) • w, step (n+1) • w] (mixed [u,v] f) x‖ ≤
      (2*C*r^(2+a))*(step n)^(1+a) := by
  let z := step (n+1) • w
  have h (y : X) (hy : ‖y-x‖ ≤ r) :
      ‖mixed [u,z,z] f y‖ ≤ C*r^(2+a)*(step n)^(1+a) := by
    apply long_increment n hr hu hw
    intro t ht u' z' hu' hz'
    have ht' : ‖t-x‖ ≤ 2*r := by linarith [norm_sub_le_norm_sub_add_norm_sub t y x]
    exact hf t ht' _ ⟨mul_pos (step_pos n) hr,mul_le_of_le_one_left hr.le (step_le n)⟩
      [u',z',z'] rfl (by simp [hu',hz'])
  rw [four_diff]
  exact (norm_sub_le _ _).trans ((add_le_add (h (x+v) (by rwa [add_sub_cancel_left]))
    (h x (by simp [hr.le]))).trans_eq (by ring))

private theorem second_derivative_bound (ha : 0 < a) (hC : 0 < C) (hr : 0 < r)
    (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r)
    (hd : ∀ y, ‖y-x‖ ≤ 2*r → DifferentiableAt ℝ f y)
    (hf : ∀ y, ‖y-x‖ ≤ 2*r → ∀ s ∈ Ioc (0:ℝ) r, ∀ l : List X,
      l.length = 3 → (∀ z ∈ l, ‖z‖ ≤ s) → ‖mixed l f y‖ ≤ C*s^(2+a)) :
    ‖mixed [u,v] (fderiv ℝ f) x‖ ≤ (2*C/(1-(1/2:ℝ)^a)+C)*r^(1+a) := by
  have hp := sub_pos.mpr (Real.rpow_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num) ha)
  have he (y : X) (hy : ‖y-x‖ ≤ r) :
      HasFDerivAt (mixed [v] f) (mixed [v] (fderiv ℝ f) y) y := by
    have hb : ‖y+v-x‖ ≤ 2*r := by
      rw [show y+v-x = y-x+v by abel]
      linarith [norm_add_le (y-x) v]
    exact ((hd _ hb).hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).add_const v)).sub
      (hd y (by linarith)).hasFDerivAt
  have h1 := he (x+u) (by rwa [add_sub_cancel_left])
  have h2 := he x (by simp [hr.le])
  have h : HasFDerivAt (mixed [u,v] f) (mixed [u,v] (fderiv ℝ f) x) x := by
    change HasFDerivAt (fwdDiff u (mixed [v] f)) (fwdDiff u (mixed [v] (fderiv ℝ f)) x) x
    exact (h1.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const u)).sub h2
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
  intro b hb
  have hw : ‖r • b‖ ≤ r := by rw [norm_smul,hb,mul_one,Real.norm_of_nonneg hr.le]
  have hl := quotient_tendsto h.differentiableAt (r • b)
  rw [h.fderiv] at hl
  have hh := quotient_remainder ha (diagonal_second hr hu hv hw hf) hl
  have h0 := hf x (by simp; positivity) r ⟨hr,le_rfl⟩ [r • b,u,v] rfl
    (by simp [hw,hu,hv])
  change ‖mixed [u,v] f (x + r • b) - mixed [u,v] f x‖ ≤ _ at h0
  rw [norm_sub_rev] at hh
  have he' := (norm_le_norm_sub_add _ _).trans (add_le_add hh h0)
  rw [map_smul,norm_smul,Real.norm_of_nonneg hr.le] at he'
  refine le_of_mul_le_mul_left (he'.trans_eq ?_) hr
  rw [show (2:ℝ)+a = 1+(1+a) by ring,Real.rpow_add hr, Real.rpow_one]
  ring

/-- Two long increments of the first derivative cost one power of
the radius in a mixed third-difference estimate. -/
private theorem DifferenceBound.derivative (ha : 0 < a)
    (hf : DifferenceBound f p 3 (2+a))
    (hd : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ f y) :
    DifferenceBound (fderiv ℝ f) p 2 (1+a) := by
  obtain ⟨C,hC,R,hR,h⟩ := hf
  obtain ⟨s,hs,hb⟩ := Metric.mem_nhds_iff.mp (hd.and h)
  have hp := sub_pos.mpr (Real.rpow_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num) ha)
  refine ⟨2*C/(1-(1/2:ℝ)^a)+C,by positivity,min R (s/4),by positivity,?_⟩
  filter_upwards [Metric.ball_mem_nhds p (show 0 < s/4 by positivity)] with x hx
  intro r hr l hl hv
  obtain ⟨u,v,rfl⟩ := List.length_eq_two.mp hl
  have hh (y : X) (hy : ‖y-x‖ ≤ 2*r) : y ∈ Metric.ball p s := by
    rw [← dist_eq_norm] at hy
    rw [Metric.mem_ball] at hx ⊢
    linarith [dist_triangle y x p,hr.2.trans (min_le_right _ _)]
  exact second_derivative_bound ha hC hr.1 (hv u (by simp)) (hv v (by simp))
    (fun y hy ↦ (hb (hh y hy)).1)
    (fun y hy t ht ↦ (hb (hh y hy)).2 t ⟨ht.1,ht.2.trans (hr.2.trans (min_le_left _ _))⟩)

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
