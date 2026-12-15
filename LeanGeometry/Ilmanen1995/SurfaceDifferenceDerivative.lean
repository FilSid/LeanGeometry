module

public import LeanGeometry.Ilmanen1995.MixedSurfaceDifferences
import all LeanGeometry.Ilmanen1995.MixedSurfaceDifferences
import all LeanGeometry.Ilmanen1995.DyadicSurfaceQuotients
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Derivatives and their Hölder bounds from mixed second differences -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff NNReal Topology

namespace SurfaceSchauder

variable {X : Type} {F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {p x v : X} {f : X → F} {C R a : ℝ}

private theorem SecondBound.differentiable [CompleteSpace F] (hf : SecondBound f x a C R)
    (ha : 0 < a) (hR : 0 < R) (hc : ContinuousAt f x) :
    DifferentiableAt ℝ f x ∧
      ∀ v, ‖v‖ ≤ R → ‖f (x+v) - f x - fderiv ℝ f x v‖ ≤
        C / (1-(1/2:ℝ)^a) * ‖v‖^(1+a) := by
  obtain ⟨D,hD⟩ := hf.exists_additive ha hR
  let K := C / (1-(1/2:ℝ)^a)
  have h (v : X) (hv : ‖v‖ ≤ R) :
      ‖f (x+v) - f x - D v‖ ≤ K * ‖v‖^(1+a) := by
    by_cases h0 : v = 0
    · simp [h0,Real.zero_rpow (show 1+a ≠ 0 by linarith)]
    have hp := norm_pos_iff.mpr h0
    rw [show K * _ = C*‖v‖^(1+a) / (1-(1/2:ℝ)^a) by unfold K; ring]
    exact quotient_remainder ha (fun n ↦ hf.diagonal hp
      ((mul_le_of_le_one_left hp.le (step_le n)).trans hv) le_rfl) (hD v)
  have hD' : Continuous D := by
    apply continuous_of_continuousAt_zero
    rw [ContinuousAt,map_zero]
    have ht : Tendsto (fun v : X ↦ K * ‖v‖^(1+a)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (show 1+a ≠ 0 by linarith)] using
        ((tendsto_id (x := 𝓝 (0:X))).norm.rpow_const
          (Or.inr (by linarith : 0 ≤ 1+a))).const_mul K
    have he : Tendsto (fun v ↦ f (x+v)-f x-D v) (𝓝 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht
      filter_upwards [Metric.ball_mem_nhds (0:X) hR] with v hv
      exact h v (by simpa using (Metric.mem_ball.mp hv).le)
    have hi : Tendsto (fun v ↦ f (x+v)) (𝓝 0) (𝓝 (f x)) :=
      hc.tendsto.comp (by simpa using (tendsto_id (x := 𝓝 (0:X))).const_add x)
    simpa using ((hi.sub_const (f x)).sub he)
  let L := D.toRealLinearMap hD'
  have hd : HasFDerivAt f L x := by
    rw [hasFDerivAt_iff_tendsto]
    have ht : Tendsto (fun y ↦ K * ‖y-x‖^a) (𝓝 x) (𝓝 0) := by
      simpa [Real.zero_rpow ha.ne'] using (((tendsto_id (x := 𝓝 x)).sub_const x).norm.rpow_const
        (Or.inr ha.le)).const_mul K
    refine squeeze_zero' (Eventually.of_forall fun y ↦ by positivity) ?_ ht
    filter_upwards [Metric.ball_mem_nhds x hR] with y hy
    by_cases he : y = x
    · simp [he,Real.zero_rpow ha.ne']
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    have hh := h (y-x) (by simpa [dist_eq_norm] using (Metric.mem_ball.mp hy).le)
    rw [add_sub_cancel,Real.rpow_add hp,Real.rpow_one] at hh
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ ‖y-x‖⁻¹)).trans_eq ?_
    field_simp
  rw [hd.fderiv]
  exact ⟨hd.differentiableAt,h⟩

private theorem derivative_oscillation (hx : SecondBound f x a C R)
    {y : X} {K : ℝ}
    (hh : ∀ z ∈ ({x,y} : Set X), ∀ v, ‖v‖ ≤ R →
      ‖f (z+v) - f z - fderiv ℝ f z v‖ ≤ K * ‖v‖^(1+a))
    (ha : 0 < a) (hC : 0 < C) (hK : 0 ≤ K) (hr : ‖y-x‖ ≤ R) :
    ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ (2*K+C)*‖y-x‖^a := by
  by_cases he : y = x
  · simp [he,Real.zero_rpow ha.ne']
  let r := ‖y-x‖
  have hp : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
  intro v hv
  let w := r • v
  have hw : ‖w‖ = r := by rw [show w = r • v from rfl,norm_smul,hv,mul_one,Real.norm_of_nonneg hp.le]
  have h0 := hh x (by simp) w (hw.le.trans hr)
  have h1 := hh y (by simp) w (hw.le.trans hr)
  rw [hw] at h0 h1
  have h2 := hx r ⟨hp,hr⟩ (y-x) w le_rfl hw.le
  simp only [mixed,fwdDiff,id_eq,add_sub_cancel] at h2
  have hi : ‖(fderiv ℝ f y - fderiv ℝ f x) w‖ ≤
      K*r^(1+a) + C*r^(1+a) + K*r^(1+a) := by
    have he : (fderiv ℝ f y - fderiv ℝ f x) w =
        (f (x+w)-f x-fderiv ℝ f x w) + ((f (y+w)-f y)-(f (x+w)-f x)) -
          (f (y+w)-f y-fderiv ℝ f y w) := by rw [sub_apply]; abel
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add h0 h2)) h1)
  rw [show w = r • v from rfl,map_smul,norm_smul,Real.norm_of_nonneg hp.le,
    Real.rpow_add hp,Real.rpow_one] at hi
  exact le_of_mul_le_mul_left (hi.trans_eq (by change _ = r * ((2*K+C)*r^a); ring)) hp

private theorem DifferenceBound.first [CompleteSpace F] (ha : 0 < a)
    (hf : DifferenceBound f p 2 (1+a)) (hc : ∀ᶠ x in 𝓝 p, ContinuousAt f x) :
    (∀ᶠ x in 𝓝 p, DifferentiableAt ℝ f x) ∧ LocalHolder (fderiv ℝ f) p a := by
  obtain ⟨C,hC,R,hR,hf⟩ := hf
  let K := C / (1-(1/2:ℝ)^a)
  have hk : 0 < K :=
    div_pos hC (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) ha))
  have hd : ∀ᶠ x in 𝓝 p, SecondBound f x a C R ∧ DifferentiableAt ℝ f x ∧
      ∀ v, ‖v‖ ≤ R → ‖f (x+v) - f x - fderiv ℝ f x v‖ ≤ K * ‖v‖^(1+a) := by
    filter_upwards [hf,hc] with x ht hc'
    have h : SecondBound f x a C R := fun r hr u v hu hv ↦
      ht r hr [u,v] rfl (by simp [hu,hv])
    exact ⟨h,h.differentiable ha hR hc'⟩
  refine ⟨hd.mono fun _ h ↦ h.2.1,(localHolder_iff ha.le).mpr ⟨2*K+C,by positivity,?_⟩⟩
  have hn : ∀ᶠ z : X × X in 𝓝 (p,p), ‖z.1-z.2‖ < R :=
    (continuous_fst.sub continuous_snd).norm.continuousAt.eventually
      (gt_mem_nhds (by simpa))
  filter_upwards [continuous_fst.continuousAt.eventually hd,
    continuous_snd.continuousAt.eventually hd,hn] with z hy hx hz
  apply derivative_oscillation hx.1 _ ha hC hk.le hz.le
  intro y h
  rcases mem_insert_iff.mp h with rfl|h
  · exact hx.2.2
  rw [mem_singleton_iff] at h
  exact h.symm ▸ hy.2.2

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
