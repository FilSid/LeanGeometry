module

public import LeanGeometry.GMT.QValued.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Calculus.TaylorIntegral
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! # Interior estimates for directional derivatives of a harmonic function -/

public section
noncomputable section
namespace LeanGeometry.QValued
open InnerProductSpace TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

variable {m n : ℕ} {U : Set (Source m)} {f : Source m → ℝ}
  {x y : Source m} {s r M : ℝ}
local notation "X" => Source m


private theorem dual_coordinates (p : X →L[ℝ] ℝ) :
    p = ∑ i, p (EuclideanSpace.basisFun (Fin m) ℝ i) • EuclideanSpace.proj i := by
  ext v
  have he := congrArg p ((EuclideanSpace.basisFun (Fin m) ℝ).sum_repr v)
  simp only [map_sum,map_smul,smul_eq_mul,EuclideanSpace.basisFun_repr] at he
  simp only [sum_apply,smul_apply,smul_eq_mul]
  exact he.symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

/-- Smoothness at any finite order by induction on harmonic first
derivatives in the coordinate directions. -/
theorem dls_harmonic_smooth (h : HarmonicAt f x) (k : ℕ) : ContDiffAt ℝ k f x := by
  induction k generalizing f with
  | zero => exact h.1.of_le (by simp)
  | succ k ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fderiv ℝ f,⟨_,h.eventually,fun y hy =>
      (hy.1.differentiableAt (by norm_num)).hasFDerivAt⟩,?_⟩
    let e := EuclideanSpace.basisFun (Fin m) ℝ
    have he : fderiv ℝ f = fun y => ∑ i, (fderiv ℝ f y) (e i) • EuclideanSpace.proj i :=
      funext fun y => dual_coordinates _
    rw [he]
    exact ContDiffAt.sum fun i _ => (ih (h.fderiv_apply (e i))).smul contDiffAt_const

private theorem harmonic_step (h : HarmonicAt f x) (v : Fin (n+1) → X) :
    iteratedFDeriv ℝ (n+1) f x v =
      fderiv ℝ (fun y => iteratedFDeriv ℝ n f y (Fin.tail v)) x (v 0) :=
  ((dls_harmonic_smooth h (n+1)).differentiableAt_iteratedFDeriv (m:=n)
    (by exact_mod_cast Nat.lt_succ_self _)).iteratedFDeriv_succ_apply_left'

/-- Every fixed directional evaluation of the iterated derivative of
a real harmonic function is harmonic. -/
theorem dls_harmonic_directional (h : HarmonicAt f x) (v : Fin n → X) :
    HarmonicAt (fun y => iteratedFDeriv ℝ n f y v) x := by
  induction n with
  | zero => simpa only [iteratedFDeriv_zero_apply] using h
  | succ n ih =>
    have hd := (ih (Fin.tail v)).fderiv_apply (v 0)
    have he : (fun y => iteratedFDeriv ℝ (n+1) f y v) =ᶠ[𝓝 x]
        fun z => fderiv ℝ (fun y => iteratedFDeriv ℝ n f y (Fin.tail v)) z (v 0) :=
      h.eventually.mono fun _ hz => harmonic_step hz v
    exact ⟨hd.1.congr_of_eventuallyEq he,(laplacian_congr_nhds he).trans hd.2⟩

private theorem gradient_bound (hs : 0 < s)
    (h : HarmonicOnNhd f (closedBall x (2*s))) (hb : ∀ z ∈ closedBall x (2*s), ‖f z‖ ≤ M) :
    ‖fderiv ℝ f x‖ ≤ 2^m * (m:ℝ) / s * M := by
  have hM := (norm_nonneg _).trans (hb x (mem_closedBall_self (by positivity)))
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  filter_upwards [ball_mem_nhds x hs] with y hy
  have hy' := mem_ball.mp hy
  have h₁ : closedBall y s ⊆ closedBall x (2*s) := by
    intro z hz
    exact mem_closedBall.mpr ((dist_triangle z y x).trans (by linarith [mem_closedBall.mp hz]))
  have h₂ : closedBall x s ⊆ closedBall x (2*s) := closedBall_subset_closedBall (by linarith)
  have he := (h.mono h₁).norm_sub_le_of_norm_le (h.mono h₂)
    (fun z hz => hb z (hz.elim (fun a => h₁ (ball_subset_closedBall a))
      (fun a => h₂ (ball_subset_closedBall a)))) hs hy'.le
  refine he.trans (le_of_eq ?_)
  rw [show Module.finrank ℝ X = m from finrank_euclideanSpace_fin,dist_eq_norm]
  ring

private theorem iterated_eval_bound (hs : 0 < s)
    (h : HarmonicOnNhd f U) (hb : ∀ z ∈ U, ‖f z‖ ≤ M)
    (hu : closedBall x (2*n*s) ⊆ U) (v : Fin n → X) :
    ‖iteratedFDeriv ℝ n f x v‖ ≤ (2^m * (m:ℝ) / s)^n * M * ∏ i, ‖v i‖ := by
  induction n generalizing x with
  | zero =>
    simp only [iteratedFDeriv_zero_apply,pow_zero,one_mul,Finset.univ_eq_empty,
      Finset.prod_empty,mul_one]
    exact hb x (hu (mem_closedBall_self (by positivity)))
  | succ n ih =>
    have h₁ (y : X) (hy : y ∈ closedBall x (2*s)) : closedBall y (2*n*s) ⊆ U := by
      intro z hz
      apply hu
      rw [Nat.cast_succ]
      exact mem_closedBall.mpr ((dist_triangle z y x).trans
        (by linarith [mem_closedBall.mp hy,mem_closedBall.mp hz]))
    have h₂ : closedBall x (2*s) ⊆ U :=
      fun y hy => h₁ y hy (mem_closedBall_self (by positivity))
    have h₃ := gradient_bound (f:=fun z => iteratedFDeriv ℝ n f z (Fin.tail v)) hs
      (fun z hz => dls_harmonic_directional (h z (h₂ hz)) (Fin.tail v))
      (fun y hy => ih (h₁ y hy) (Fin.tail v))
    rw [harmonic_step (h x (h₂ (mem_closedBall_self (by positivity)))) v]
    refine (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right h₃ (norm_nonneg _)).trans (le_of_eq ?_))
    rw [Fin.prod_univ_succ (fun i => ‖v i‖),pow_succ]
    simp only [Fin.tail]
    ring

/-- Interior derivative bound using the same radial gap for every
differentiation. -/
theorem dls_harmonic_iterated_bound (hs : 0 < s) (hM : 0 ≤ M)
    (h : HarmonicOnNhd f U) (hb : ∀ z ∈ U, ‖f z‖ ≤ M)
    (hu : closedBall x (2*n*s) ⊆ U) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ (2^m * (m:ℝ) / s)^n * M :=
  ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    (iterated_eval_bound hs h hb hu)

end LeanGeometry.QValued
