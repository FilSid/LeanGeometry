module

public import LeanGeometry.GMT.QValued.DLSRateEndpoint
import LeanGeometry.GMT.QValued.DLSEnergyDecayPlanar

/-! # The missing zero-frequency alternative in Proposition 5.2 -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Metric Filter Set Bornology
open scoped Topology
attribute [local instance] matchingMetric

local notation "X" => Source 2
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "𝓝₊" => 𝓝[>] (0:ℝ)

variable {n Q : ℕ} {α γ R r : ℝ} {x : Source 2} {f : Source 2 → Sym (Source n) Q}
local notation "V" => (Opens.mk (ball x R) isOpen_ball)
local notation "D" => dlsBallEnergy f x
local notation "H" => dlsHeight f x
local notation "I" => dlsFrequency f x
local notation "M" => dlsRateHeight f x 0

theorem dls_scaled_height_center (hR : 0 < R) (hc : ContinuousOn f (ball x R)) :
    Tendsto M 𝓝₊ (𝓝 ((σ).real univ * matchingDist (f x) (Sym.replicate Q 0)^2)) := by
  let u (y : X) := matchingDist (f y) (Sym.replicate Q 0) ^ 2
  have hu : ContinuousOn u (ball x R) :=
    (continuous_dist.comp_continuousOn (hc.prodMk (continuousOn_const
      (c := Sym.replicate Q (0 : Source n))))).pow 2
  let t := R/2
  have ht : 0 < t := half_pos hR
  have hsub := closedBall_subset_ball (x := x) (half_lt_self hR)
  obtain ⟨C,hC⟩ := (isCompact_closedBall x t).exists_bound_of_continuousOn (hu.mono hsub)
  have hmem (s : ℝ) (hs : s ∈ Icc 0 t) (θ : S) :
      x + s • (θ : X) ∈ closedBall x t :=
    mem_closedBall.mpr ((dls_dist_polar x hs.1 θ).trans_le hs.2)
  let g (s : ℝ) := ∫ θ : S, u (x + s • (θ : X)) ∂σ
  have h : ContinuousOn g (Icc 0 t) := by
    apply continuousOn_of_dominated (bound := fun _ => C)
    · intro s hs
      have hmap : Continuous (fun θ : S => x + s • (θ : X)) := by fun_prop
      exact (hu.comp_continuous hmap (fun θ => hsub (hmem s hs θ))).aestronglyMeasurable
    · exact fun s hs => Eventually.of_forall fun θ => hC _ (hmem s hs θ)
    · exact integrable_const _
    · exact Eventually.of_forall fun θ => hu.comp (by fun_prop)
        (fun s hs => hsub (hmem s hs θ))
  have h0 : g 0 = (σ).real univ * u x := by simp [g,smul_eq_mul]
  rw [show matchingDist (f x) (Sym.replicate Q 0) ^2 = u x from rfl,← h0]
  have hlim := (h 0 (left_mem_Icc.mpr ht.le)).tendsto.mono_left
    (show 𝓝₊ ≤ 𝓝[Icc (0:ℝ) t] 0 from nhdsWithin_le_of_mem (Icc_mem_nhdsGT ht))
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  simp [g,u,dlsRateHeight,dlsHeight,dlsSurfaceIntegral,hs'.ne']

private theorem height_error {L K : ℝ} (hγ : 0 < γ)
    (hl : Tendsto M 𝓝₊ (𝓝 L))
    (hd : ∀ t ∈ Ioo 0 R, HasDerivAt M (2/t*D t) t)
    (he : ∀ t ∈ Ioo 0 R, D t ∈ Icc (0:ℝ) (K*t^γ)) (hr : r ∈ Ioo 0 R) :
    M r - L ∈ Icc (0:ℝ) (2*K/γ*r^γ) := by
  have hm : MonotoneOn M (Ioo 0 R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have h := interior_subset ht
    rw [(hd t h).deriv]
    exact mul_nonneg (div_nonneg (by norm_num) h.1.le) (he t h).1
  let w (t : ℝ) := M t - 2*K/γ*t^γ
  have hw (t : ℝ) (ht : t ∈ Ioo 0 R) :
      HasDerivAt w (2/t*D t - 2*K/γ*(γ*t^(γ-1))) t :=
    (hd t ht).sub ((Real.hasDerivAt_rpow_const (p:=γ) (Or.inl ht.1.ne')).const_mul _)
  have ha : AntitoneOn w (Ioo 0 R) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
      (fun t ht => (hw t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hw t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have hv := interior_subset ht
    have h₀ := hv.1
    rw [(hw t hv).deriv,sub_nonpos]
    refine (mul_le_mul_of_nonneg_left (he t hv).2 (by positivity : 0 ≤ 2/t)).trans ?_
    rw [Real.rpow_sub_one h₀.ne']
    apply le_of_eq
    field_simp
  have hwlim : Tendsto w 𝓝₊ (𝓝 L) := by
    have h := (Real.continuousAt_rpow_const 0 γ (.inr hγ.le)).continuousWithinAt (s:=Ioi 0)
    simpa [w,Real.zero_rpow hγ.ne'] using hl.sub (h.tendsto.const_mul (2*K/γ))
  constructor
  · refine sub_nonneg.mpr (le_of_tendsto hl ?_)
    filter_upwards [Ioo_mem_nhdsGT hr.1] with t ht
    exact hm ⟨ht.1,ht.2.trans hr.2⟩ hr ht.2.le
  · rw [sub_le_comm]
    refine ge_of_tendsto hwlim ?_
    filter_upwards [Ioo_mem_nhdsGT hr.1] with t ht
    exact ha ⟨ht.1,ht.2.trans hr.2⟩ hr ht.2.le

variable [NeZero n] [NeZero Q]

/-- At a nonzero central value the limiting frequency and energy vanish.
The height limit is the area of the circle times the squared central norm. -/
theorem dls_rate_nonzero_center (hm : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R))
    (hR : 0 < R) (hz : f x ≠ Sym.replicate Q 0) :
    Tendsto I 𝓝₊ (𝓝 0) ∧ ∃ C > (0:ℝ), ∃ L > (0:ℝ),
      L = (σ).real univ * matchingDist (f x) (Sym.replicate Q 0)^2 ∧
      ∀ r ∈ Ioo 0 R, DLSRateBounds f x 0 (2/(Q:ℝ)) C L 0 r := by
  let L := (σ).real univ * matchingDist (f x) (Sym.replicate Q 0)^2
  have hL : 0 < L := by
    have hs : 0 < (σ).real univ := ENNReal.toReal_pos
      (Measure.measure_univ_pos.mpr (Measure.toSphere_ne_zero _)).ne' (measure_ne_top _ _)
    have he : 0 < matchingDist (f x) (Sym.replicate Q 0) := dist_pos.mpr hz
    exact mul_pos hs (pow_pos he _)
  let β := 2/(Q:ℝ)
  have hβ : 0 < β := div_pos two_pos (by exact_mod_cast NeZero.pos Q)
  let K := D R / R^β + 1
  have hK : 0 < K := by
    have h0 : 0 ≤ D R := hm.sobolev.hasBallEnergy.nonneg
    unfold K
    positivity
  have he (t) (ht : t ∈ Ioo 0 R) : D t ∈ Icc (0:ℝ) (K*t^β) := by
    refine ⟨(hm.sobolev.mono (ball_subset_ball ht.2.le)).hasBallEnergy.nonneg,?_⟩
    refine (hm.planar_energy_decay isBounded_ball (Subset.refl _) ht.1 ht.2.le).trans ?_
    rw [Real.div_rpow ht.1.le hR.le,div_mul_eq_mul_div,mul_comm,← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.rpow_nonneg ht.1.le _)
  have hd (t) (ht : t ∈ Ioo 0 R) : HasDerivAt M (2/t*D t) t := by
    have h := (dls_hasDerivAt_height isBounded_ball hm hc (Subset.refl _) ht).div
      (hasDerivAt_id' t) ht.1.ne'
    have heq : M = fun s => H s / s := by funext s; simp [dlsRateHeight]
    rw [heq]
    convert h using 1
    push_cast
    have ht' := ht.1
    field_simp
    ring
  have hl : Tendsto M 𝓝₊ (𝓝 L) := dls_scaled_height_center hR hc
  have hb := fun r hr => height_error hβ hl hd he (r:=r) hr
  have hi (t) (ht : t ∈ Ioo 0 R) : I t ∈ Icc (0:ℝ) (K/L*t^β) := by
    have h₁ : L ≤ M t := sub_nonneg.mp (hb t ht).1
    have h₂ : 0 < M t := hL.trans_le h₁
    have heq : I t = D t / M t := by
      simp only [dlsFrequency,dlsRateHeight,mul_zero,zero_add,Real.rpow_one,
        div_div_eq_mul_div]
      rw [mul_comm]
    rw [heq,div_mul_eq_mul_div]
    exact ⟨div_nonneg (he t ht).1 h₂.le,
      (div_le_div_of_nonneg_right (he t ht).2 h₂.le).trans
        (div_le_div_of_nonneg_left (mul_nonneg hK.le (Real.rpow_nonneg ht.1.le _)) hL h₁)⟩
  constructor
  · have hpow := (Real.continuousAt_rpow_const 0 β (.inr hβ.le)).continuousWithinAt (s:=Ioi 0)
    have hv : Tendsto (fun t : ℝ => K/L*t^β) 𝓝₊ (𝓝 0) := by
      simpa [Real.zero_rpow hβ.ne'] using hpow.tendsto.const_mul (K/L)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hR] with t ht using (hi t ht).1
    · filter_upwards [Ioo_mem_nhdsGT hR] with t ht using (hi t ht).2
  · let C := max K (max (K/L) (2*K/β))
    refine ⟨C,lt_max_of_lt_left hK,L,hL,rfl,fun t ht => ?_⟩
    have hb' {b a : ℝ} (h : a ∈ Icc (0:ℝ) (b*t^β)) (hle : b ≤ C) :
        a ∈ Icc (0:ℝ) (C*t^β) :=
      ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ht.1.le _))⟩
    refine ⟨?_,hb' (hb t ht) (le_max_of_le_right (le_max_right _ _)),?_⟩
    · rw [sub_zero]
      exact hb' (hi t ht) (le_max_of_le_right (le_max_left _ _))
    · rw [mul_zero,Real.rpow_zero,div_one,sub_zero]
      exact hb' (he t ht) (le_max_left _ _)

/-- Proposition 5.2 with the original positive-energy hypothesis.
All three rates hold up to the trace. The limiting energy can vanish,
precisely when the center does not map to the zero configuration. -/
theorem dls_proposition_5_2_corrected (hm : IsDirMinimizing V f)
    (hc : ContinuousOn f (ball x R)) (hR : 0 < R) (hD : 0 < D R)
    (ht : HasSobolevTrace V f f) :
    ∃ α ≥ (0:ℝ), Tendsto I 𝓝₊ (𝓝 α) ∧
      ∃ γ > (0:ℝ), ∃ C > (0:ℝ), ∃ H₀ > (0:ℝ), ∃ D₀ ≥ (0:ℝ), D₀ = α*H₀ ∧
        (0 < D₀ ↔ f x = Sym.replicate Q 0) ∧
        ∀ r ∈ Ioc 0 R, DLSRateBounds f x α γ C H₀ D₀ r := by
  by_cases hz : f x = Sym.replicate Q 0
  · obtain ⟨a,ha,hl,b,hb,C,hC,L,hL,E,hE,he,h⟩ :=
      dls_proposition_5_2_up_to_trace hm hc hR hz hD ht
    exact ⟨a,ha.le,hl,b,hb,C,hC,L,hL,E,hE.le,he,iff_of_true hE hz,h⟩
  obtain ⟨hl,C,hC,L,hL,_,h⟩ := dls_rate_nonzero_center hm hc hR hz
  have hb : 0 < 2/(Q:ℝ) := div_pos two_pos (by exact_mod_cast NeZero.pos Q)
  exact ⟨0,le_rfl,hl,_,hb,C,hC,L,hL,0,le_rfl,(zero_mul _).symm,iff_of_false (lt_irrefl _) hz,
    dls_rate_to_trace hm hc hR ht hL h⟩

end LeanGeometry.QValued
