module

public import LeanGeometry.GMT.QValued.DLSComplexTrace
import LeanGeometry.GMT.QValued.DLSDenseGradientLimit
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! # Weak partial bounds from smooth local double covers

Scalar tests constant on the branch set can be pinched near that value.
The resulting functions are locally Lipschitz everywhere. Passing to the
limit costs no energy.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open InnerProductSpace TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff ComplexConjugate
attribute [local instance] matchingMetric

variable {n k : ℕ}
local notation "X" => Source 2
local notation "Y" => Source n
local notation "𝔹" => ball (0:X) 1
local notation "𝒟" => dlsUnitBall X
local notation "𝔹c" => closedBall (0:X) 1
local notation "μ" => volume.restrict 𝔹
local notation "𝔻" => ball (0:ℂ) 1
local notation "e" => fun j : Fin 2 => EuclideanSpace.single j (1:ℝ)

variable {u : X → ℝ} {b : Fin 2 → X → ℝ}

private theorem weak_lift {K : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith K f)
    (he : EqOn u f 𝔹) (j : Fin 2) :
    IsWeakPartial 𝔹 u (fun x => lineDeriv ℝ f x (e j)) j := by
  intro φ hφ hc hs
  obtain ⟨_, hφl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hφ (by simp)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport (fun hy => hx (hs hy))])]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun hy => hx (hs hy))])]
  rw [LipschitzWith.integral_lineDeriv_mul_eq hf hφl hc,← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [(hφ.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv,map_neg,neg_mul,mul_comm]
  by_cases hx : x ∈ 𝔹
  · rw [show u x = f x from he hx]
  · simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun hy => hx (hs hy))]

private theorem slope_bound {f : X → ℝ} {v : X → Y} {x d : X} (hf : DifferentiableAt ℝ f x)
    (hv : DifferentiableAt ℝ v x)
    (h : ∀ᶠ y in 𝓝 x, dist (f y) (f x) ≤ Real.sqrt 2 * dist (v y) (v x)) :
    |lineDeriv ℝ f x d| ≤ Real.sqrt 2 * ‖fderiv ℝ v x d‖ := by
  rw [hf.lineDeriv_eq_fderiv,← Real.norm_eq_abs]
  have hl (z : X → ℝ) (hz : DifferentiableAt ℝ z x) :
      HasDerivAt (fun t : ℝ => z (x + t • d)) (fderiv ℝ z x d) 0 :=
    hz.hasFDerivAt.hasLineDerivAt d
  have hr : HasDerivAt (fun t : ℝ => v (x + t • d)) (fderiv ℝ v x d) 0 :=
    hv.hasFDerivAt.hasLineDerivAt d
  apply le_of_tendsto_of_tendsto (hl f hf).tendsto_slope_zero.norm
    (hr.tendsto_slope_zero.norm.const_mul (Real.sqrt 2))
  have ht : Tendsto (fun t : ℝ => x + t • d) (𝓝[≠] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x:=x)).add
      ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0)).smul_const d)
  filter_upwards [ht.eventually h] with t ht'
  simp only [zero_add,zero_smul,add_zero,norm_smul,← dist_eq_norm]
  rw [mul_left_comm (Real.sqrt 2)]
  exact mul_le_mul_of_nonneg_left ht' (norm_nonneg _)

private def flat (c ε t : ℝ) := max (t-ε) (min (t+ε) c)

private theorem flat_lip (c ε : ℝ) : LipschitzWith 1 (flat c ε) := by
  have h : LipschitzWith 1 (fun t : ℝ => t - ε) :=
    LipschitzWith.of_dist_le_mul fun x y => by rw [dist_sub_right,NNReal.coe_one,one_mul]
  have h' : LipschitzWith 1 (fun t : ℝ => t + ε) :=
    LipschitzWith.of_dist_le_mul fun x y => by rw [dist_add_right,NNReal.coe_one,one_mul]
  simpa only [max_eq_left zero_le_one,max_self] using! h.max (h'.min (LipschitzWith.const c))

theorem dls_pair_scalar_bound (hb : ∀ j, MemLp (b j) 2 μ) (hn : ∀ j x, 0 ≤ b j x)
    (hc : Continuous u) (c : ℝ)
    (h : ∀ x, u x ≠ c → ∃ v : X → Y, ContDiffAt ℝ 1 v x ∧
      (∀ y z, dist (u y) (u z) ≤ Real.sqrt 2 * dist (v y) (v z)) ∧
      ∀ j, Real.sqrt 2 * ‖fderiv ℝ v x (e j)‖ ≤ b j x) :
    DLSScalarBound 𝒟 2 u b := by
  let ε (i : ℕ) := 1 / ((i:ℝ) + 1)
  let w (i : ℕ) := flat c (ε i) ∘ u
  have hp (i : ℕ) : 0 < ε i := by unfold ε; positivity
  have h₁ (i : ℕ) : ε i ≤ 1 := by unfold ε; exact (div_le_one (by positivity)).mpr (by simp)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hw (i : ℕ) : DLSScalarBound 𝒟 2 (w i) b := by
    have he (x : X) (hx : u x = c) : ∀ᶠ y in 𝓝 x, w i y = c := by
      filter_upwards [hc.continuousAt.eventually (ball_mem_nhds (u x) (hp i))] with y hy
      rw [hx,Real.dist_eq,abs_lt] at hy
      change max _ (min _ c) = c
      rw [min_eq_right (by linarith),max_eq_right (by linarith)]
    have hl : LocallyLipschitzOn 𝔹c (w i) := by
      intro x _
      by_cases hx : u x = c
      · refine ⟨0,_,mem_nhdsWithin_of_mem_nhds (he x hx),?_⟩
        exact LipschitzOnWith.of_dist_le_mul fun y hy z hz => by
          rw [show w i y = c from hy,show w i z = c from hz,dist_self]
          positivity
      obtain ⟨v,hv,hv',_⟩ := h x hx
      obtain ⟨K,U,hU,hL⟩ := hv.exists_lipschitzOnWith
      refine ⟨⟨Real.sqrt 2 * K,by positivity⟩,U,mem_nhdsWithin_of_mem_nhds hU,?_⟩
      apply LipschitzOnWith.of_dist_le_mul
      intro y hy z hz
      refine ((flat_lip c (ε i)).dist_le_mul (u y) (u z)).trans ?_
      rw [NNReal.coe_one,one_mul]
      exact (hv' y z).trans ((mul_le_mul_of_nonneg_left (hL.dist_le_mul y hy z hz)
        (Real.sqrt_nonneg _)).trans_eq (mul_assoc ..).symm)
    obtain ⟨K,hK⟩ := hl.exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
    obtain ⟨f,hf,hf'⟩ := (hK.mono ball_subset_closedBall).extend_real
    have hm : MemLp (w i) 2 μ := by
      have hci : Continuous (w i) := (flat_lip c (ε i)).continuous.comp hc
      exact (memLp_two_iff_integrable_sq hci.aestronglyMeasurable).mpr
        (((hci.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
          ball_subset_closedBall)
    refine ⟨hm,fun j => ⟨_,(hf.memLp_lineDeriv (e j)).mono_exponent le_top,
      weak_lift hf hf' j,?_⟩⟩
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae hf.ae_differentiableAt]
      with x hx hd
    have heq : w i =ᶠ[𝓝 x] f := mem_of_superset (isOpen_ball.mem_nhds hx) hf'
    by_cases hx' : u x = c
    · have he' : f =ᶠ[𝓝 x] fun _ => c := heq.symm.trans (he x hx')
      rw [hd.lineDeriv_eq_fderiv,he'.fderiv_eq,fderiv_const_apply,zero_apply,
        abs_zero]
      exact hn _ _
    obtain ⟨v,hv,hv',hle⟩ := h x hx'
    refine le_trans (slope_bound hd (hv.differentiableAt (by simp)) ?_) (hle j)
    filter_upwards [heq] with y hy
    rw [← hy,← heq.eq_of_nhds]
    exact ((flat_lip c (ε i)).dist_le_mul _ _).trans
      (by rw [NNReal.coe_one,one_mul]; exact hv' y x)
  have ht (x : X) : Tendsto (fun i => w i x) atTop (𝓝 (u x)) := by
    have hl : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have ha : Tendsto (fun _ : ℕ => u x) atTop (𝓝 (u x)) := tendsto_const_nhds
    simpa only [w,flat,Function.comp_apply,sub_zero,add_zero,max_eq_left (min_le_left _ _)] using
      (ha.sub hl).max ((ha.add hl).min (tendsto_const_nhds (x:=c)))
  have hu : MemLp u 2 μ := (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
    (((hc.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall)
  have hbound (i) (x : X) : |w i x| ≤ |u x| + 1 := by
    change |max (u x - ε i) (min (u x + ε i) c)| ≤ _
    rw [abs_le]
    exact ⟨le_max_of_le_left (by linarith [neg_abs_le (u x),h₁ i]),
      max_le (by linarith [le_abs_self (u x),hp i])
        (min_le_of_left_le (by linarith [le_abs_self (u x),h₁ i]))⟩
  refine ⟨hu,fun j => ?_⟩
  exact dls_dominated_weak_partial_of_bound isBounded_ball one_le_two (hb j)
    (fun i => (hw i).2 j) (fun i => (hw i).1)
    (((hu.integrable one_le_two).abs).add (integrable_const 1))
    (fun i => Eventually.of_forall (hbound i)) (Eventually.of_forall ht)

end LeanGeometry.QValued
