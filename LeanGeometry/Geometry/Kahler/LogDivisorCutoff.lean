module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! # Smooth logarithmic cutoffs along a divisor

For the geometric construction in Xu–Zhang, Lemma 4.1, let `u` be the
squared norm of a defining section on a resolution. The cutoffs extend by
zero over its zero set. We start the positive denominators at `j + 1`.
-/

public section
namespace LeanGeometry.Kahler

open Filter Set
open scoped ContDiff Manifold Topology

/-- A smooth convex primitive, normalized at one. -/
@[expose] noncomputable def singularCutoffProfile (t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..t, expNegInvGlue s) / (∫ s in (0 : ℝ)..1, expNegInvGlue s)

private theorem profile_mass_pos : 0 < ∫ s in (0 : ℝ)..1, expNegInvGlue s :=
  intervalIntegral.integral_pos zero_lt_one
    (expNegInvGlue.contDiff (n := ⊤)).continuous.continuousOn
    (fun s _ ↦ expNegInvGlue.nonneg s) ⟨1, right_mem_Icc.mpr zero_le_one,
      expNegInvGlue.pos_of_pos zero_lt_one⟩

theorem singularCutoffProfile_eq_zero {t : ℝ} (ht : t ≤ 0) : singularCutoffProfile t = 0 := by
  unfold singularCutoffProfile
  suffices h : (∫ s in (0 : ℝ)..t, expNegInvGlue s) = 0 by rw [h, zero_div]
  apply intervalIntegral.integral_zero_ae
  filter_upwards with s hs
  rw [uIoc_of_ge ht] at hs
  exact expNegInvGlue.zero_of_nonpos hs.2

@[simp] theorem singularCutoffProfile_one : singularCutoffProfile 1 = 1 :=
  div_self profile_mass_pos.ne'

private theorem hasDerivAt_profile (t : ℝ) :
    HasDerivAt singularCutoffProfile
      (expNegInvGlue t / (∫ s in (0 : ℝ)..1, expNegInvGlue s)) t := by
  have hc := (expNegInvGlue.contDiff (n := ⊤)).continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).div_const _

theorem contDiff_singularCutoffProfile : ContDiff ℝ ∞ singularCutoffProfile := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun t ↦ (hasDerivAt_profile t).differentiableAt, ?_⟩
  rw [show deriv singularCutoffProfile = _ from funext (fun t ↦ (hasDerivAt_profile t).deriv)]
  exact expNegInvGlue.contDiff.div_const _

theorem monotone_singularCutoffProfile : Monotone singularCutoffProfile := by
  apply monotone_of_deriv_nonneg (contDiff_infty_iff_deriv.mp contDiff_singularCutoffProfile).1
  intro t
  rw [(hasDerivAt_profile t).deriv]
  exact div_nonneg (expNegInvGlue.nonneg _) profile_mass_pos.le

theorem monotone_deriv_singularCutoffProfile : Monotone (deriv singularCutoffProfile) := by
  intro s t h
  rw [(hasDerivAt_profile s).deriv, (hasDerivAt_profile t).deriv]
  exact div_le_div_of_nonneg_right (expNegInvGlue.monotone h) profile_mass_pos.le

theorem convexOn_singularCutoffProfile : ConvexOn ℝ univ singularCutoffProfile :=
  monotone_deriv_singularCutoffProfile.convexOn_univ_of_deriv
    (contDiff_infty_iff_deriv.mp contDiff_singularCutoffProfile).1

variable {X : Type*} {u : X → ℝ} {x : X}

/-- Apply the profile to `1 + log u / (j+1)` on the positive locus and
extend by zero. Here `u` represents a squared norm. -/
@[expose] noncomputable def logDivisorCutoff (u : X → ℝ) (j : ℕ) (x : X) : ℝ :=
  if 0 < u x then singularCutoffProfile (1 + Real.log (u x) / (j + 1 : ℝ)) else 0

theorem logDivisorCutoff_of_pos (j : ℕ) (h : 0 < u x) :
    logDivisorCutoff u j x = singularCutoffProfile (1 + Real.log (u x) / (j + 1 : ℝ)) :=
  ite_eq_left h

theorem logDivisorCutoff_mem_Icc (j : ℕ) (h : u x ≤ 1) :
    logDivisorCutoff u j x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : 0 < u x
  · rw [logDivisorCutoff_of_pos j hx]
    constructor
    · rcases le_total (1 + Real.log (u x) / (j + 1 : ℝ)) 0 with ht | ht
      · exact (singularCutoffProfile_eq_zero ht).ge
      · exact (singularCutoffProfile_eq_zero le_rfl).ge.trans (monotone_singularCutoffProfile ht)
    · apply le_trans _ singularCutoffProfile_one.le
      exact monotone_singularCutoffProfile (add_le_of_nonpos_right
        (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hx.le h) (by positivity)))
  · rw [logDivisorCutoff, ite_eq_right hx]
    exact ⟨le_rfl, zero_le_one⟩

variable [TopologicalSpace X] {V E : Set X}

/-- Every fixed cutoff vanishes on a neighborhood of every zero of `u`. -/
theorem logDivisorCutoff_eventuallyEq_zero (j : ℕ) (hc : ContinuousWithinAt u V x)
    (hx : u x = 0) : logDivisorCutoff u j =ᶠ[𝓝[V] x] fun _ ↦ 0 := by
  have hlt : u x < Real.exp (-(j + 1 : ℝ)) := hx ▸ Real.exp_pos _
  filter_upwards [hc.eventually (gt_mem_nhds hlt)] with y hy
  by_cases hp : 0 < u y
  · rw [logDivisorCutoff_of_pos j hp]
    apply singularCutoffProfile_eq_zero
    have hlog := ((Real.log_lt_iff_lt_exp hp).mpr hy).le
    refine le_trans (b := 1 + -(1 : ℝ)) (add_le_add le_rfl ?_) (add_neg_cancel _).le
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < j + 1), neg_one_mul]
    exact hlog
  · exact ite_eq_right hp

/-- The positive locus needs no common lower bound for the squared norm.
The joint limit as the index tends to infinity and the point varies
gives locally uniform convergence. -/
theorem tendstoLocallyUniformlyOn_logDivisorCutoff (hc : ContinuousOn u V)
    (hp : ∀ x ∈ V, 0 < u x) :
    TendstoLocallyUniformlyOn (logDivisorCutoff u) (fun _ ↦ 1) atTop V := by
  refine tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun x hx ↦ ?_
  have h₁ : Tendsto (fun p : ℕ × X ↦ 1 / ((p.1 : ℝ) + 1))
      (atTop ×ˢ 𝓝[V] x) (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_fst
  have h₂ : Tendsto (fun p : ℕ × X ↦ u p.2) (atTop ×ˢ 𝓝[V] x) (𝓝 (u x)) :=
    (hc x hx).tendsto.comp tendsto_snd
  have h := (((h₂.log (hp x hx).ne').mul h₁).const_add 1)
  simp only [mul_zero, add_zero, ← mul_div_assoc, mul_one] at h
  have hF := contDiff_singularCutoffProfile.continuous.continuousAt.tendsto.comp h
  rw [singularCutoffProfile_one] at hF
  refine Tendsto.mono_right ((tendsto_const_nhds (x := (1 : ℝ))).prodMk_nhds ?_)
    (nhds_le_uniformity _)
  refine hF.congr' ?_
  filter_upwards [h₂.eventually (lt_mem_nhds (hp x hx))] with p hpos
  exact (logDivisorCutoff_of_pos p.1 hpos).symm

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ B H}
    [ChartedSpace H X]

/-- Smoothness across the zero set only needs continuity of the squared
norm there. Away from it the logarithm is smooth by composition. -/
theorem contMDiffOn_logDivisorCutoff (hc : ContinuousOn u V)
    (hE : ∀ x ∈ V, u x = 0 ↔ x ∈ E) (hn : ∀ x ∈ V, 0 ≤ u x)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (V \ E)) (j : ℕ) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (logDivisorCutoff u j) V := by
  intro x hx
  by_cases he : x ∈ E
  · exact contMDiffWithinAt_const.congr_of_eventuallyEq_of_mem
      (logDivisorCutoff_eventuallyEq_zero j (hc x hx) ((hE x hx).mpr he)) hx
  have hp := lt_of_le_of_ne (hn x hx) (Ne.symm (mt (hE x hx).mp he))
  have hpos : ∀ᶠ y in 𝓝[V] x, 0 < u y := (hc x hx).eventually (lt_mem_nhds hp)
  have hmem : V \ E ∈ 𝓝[V] x := by
    filter_upwards [self_mem_nhdsWithin, hpos] with y hy hpy
    exact ⟨hy, mt (hE y hy).mpr hpy.ne'⟩
  have hd : ContDiffAt ℝ ∞
      (fun s ↦ singularCutoffProfile (1 + Real.log s / (j + 1 : ℝ))) (u x) :=
    contDiff_singularCutoffProfile.contDiffAt.comp _ (contDiffAt_const.add
      ((Real.contDiffAt_log.mpr hp.ne').div_const _))
  refine (hd.contMDiffAt.comp_contMDiffWithinAt x
    ((hu x ⟨hx, he⟩).mono_of_mem_nhdsWithin hmem)).congr_of_eventuallyEq_of_mem ?_ hx
  exact hpos.mono fun _ hy ↦ logDivisorCutoff_of_pos j hy

variable {Y : Type*} [TopologicalSpace Y] {q : X → Y} {D K U S : Set Y}

/-- Closedness of the resolution turns vanishing near every point of
each exceptional fiber into vanishing over an open set downstairs. -/
theorem exists_open_logDivisorCutoff_eq_zero (hq : IsProperMap q) (hU : IsOpen U)
    (hc : ContinuousOn u (q ⁻¹' U)) (hz : ∀ x ∈ q ⁻¹' (U ∩ S), u x = 0) (k : ℕ) :
    ∃ W, IsOpen W ∧ U ∩ S ⊆ W ∧ W ⊆ U ∧ EqOn (logDivisorCutoff u k) (fun _ ↦ 0) (q ⁻¹' W) := by
  let A := {y | ∀ x ∈ q ⁻¹' {y}, logDivisorCutoff u k x = 0}
  refine ⟨U ∩ interior A, hU.inter isOpen_interior, ?_, inter_subset_left, ?_⟩
  · intro y hy
    refine ⟨hy.1, mem_interior_iff_mem_nhds.mpr ?_⟩
    apply hq.isClosedMap.eventually_nhds_fiber (p := fun x ↦ logDivisorCutoff u k x = 0)
    intro x hx
    have hx' : q x ∈ U ∩ S := (show q x = y from hx).symm ▸ hy
    have h := logDivisorCutoff_eventuallyEq_zero k (hc x hx'.1) (hz x hx')
    rwa [(hU.preimage hq.continuous).nhdsWithin_eq hx'.1] at h
  · intro x hx
    exact (show q x ∈ A from interior_subset hx.2) x rfl

variable {R : Type*} [TopologicalSpace R] {i : R → Y} {b : R → X}
    {B' : Type*} [NormedAddCommGroup B'] [NormedSpace ℝ B']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ B' H'}
    [ChartedSpace H' R]

/-- The geometric part of Xu–Zhang, Lemma 4.1. Here `q` is proper, `i`
parametrizes the regular locus, and `b` is its smooth lift. The squared
norm `u` is given over an open neighborhood `D` of the compact set `K`.
One constant rescales it near the entire inverse image of the closure
of the smaller neighborhood. The same functions are smooth upstairs
and after restriction via the lift. -/
theorem exists_logDivisorCutoff_of_properMap [LocallyCompactSpace Y] [RegularSpace Y]
    (hq : IsProperMap q) (hK : IsCompact K) (hD : IsOpen D) (hKD : K ⊆ D)
    (hb : ContMDiffOn J I ∞ b (i ⁻¹' D)) (hqb : ∀ r ∈ i ⁻¹' D, q (b r) = i r)
    (hc : ContinuousOn u (q ⁻¹' D)) (hn : ∀ x ∈ q ⁻¹' D, 0 ≤ u x)
    (hz : ∀ x ∈ q ⁻¹' D, u x = 0 ↔ q x ∉ range i)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (q ⁻¹' (D ∩ range i))) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ closure U ⊆ D ∧ IsCompact (closure U) ∧
      ∃ c : ℝ, 0 < c ∧
      let v := fun x ↦ u x / c
      let χ := logDivisorCutoff v
      (∀ᶠ x in 𝓝ˢ (q ⁻¹' closure U), v x ≤ 1) ∧
      (∀ k, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (χ k) (q ⁻¹' U)) ∧
      (∀ k x, x ∈ q ⁻¹' U → χ k x ∈ Icc (0 : ℝ) 1) ∧
      (∀ k, ∃ W, IsOpen W ∧ U \ range i ⊆ W ∧ W ⊆ U ∧ EqOn (χ k) (fun _ ↦ 0) (q ⁻¹' W)) ∧
      TendstoLocallyUniformlyOn χ (fun _ ↦ 1) atTop (q ⁻¹' (U ∩ range i)) ∧
      (∀ k, ContMDiffOn J 𝓘(ℝ, ℝ) ∞ (χ k ∘ b) (i ⁻¹' U)) ∧
      TendstoLocallyUniformlyOn (fun k ↦ χ k ∘ b) (fun _ ↦ 1) atTop (i ⁻¹' U) := by
  obtain ⟨U, hU, hKU, hUD, hcl⟩ := exists_open_between_and_isCompact_closure hK hD hKD
  obtain ⟨m, hm⟩ := (hq.isCompact_preimage hcl).bddAbove_image (hc.mono (preimage_mono hUD))
  obtain ⟨c, hcm⟩ := exists_gt (max m 0)
  have hcp := lt_of_le_of_lt (le_max_right m 0) hcm
  refine ⟨U, hU, hKU, hUD, hcl, c, hcp, ?_⟩
  let v := fun x ↦ u x / c
  have hsub : U ⊆ D := subset_closure.trans hUD
  have hv : ContinuousOn v (q ⁻¹' U) := (hc.mono (preimage_mono hsub)).div_const _
  have hnv : ∀ x ∈ q ⁻¹' U, 0 ≤ v x := fun x hx ↦ div_nonneg (hn x (hsub hx)) hcp.le
  have hzv : ∀ x ∈ q ⁻¹' U, v x = 0 ↔ q x ∉ range i := fun x hx ↦ by
    simp only [v, div_eq_zero_iff, hcp.ne', or_false, hz x (hsub hx)]
  have hv₁ : ∀ᶠ x in 𝓝ˢ (q ⁻¹' closure U), v x ≤ 1 := by
    refine eventually_nhdsSet_iff_forall.mpr fun x hx ↦ ?_
    have hl : u x < c := (hm (mem_image_of_mem u hx)).trans_lt ((le_max_left m 0).trans_lt hcm)
    have hcx := hc.continuousAt ((hD.preimage hq.continuous).mem_nhds (hUD hx))
    filter_upwards [hcx.eventually (gt_mem_nhds hl)] with y hy
    exact (div_le_one hcp).mpr hy.le
  have hχ (k : ℕ) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (logDivisorCutoff v k) (q ⁻¹' U) := by
    refine contMDiffOn_logDivisorCutoff (E := q ⁻¹' (range i)ᶜ) hv hzv hnv ?_ k
    have hd : ContDiff ℝ ∞ (fun s : ℝ ↦ s / c) := contDiff_id.div_const _
    refine hd.contMDiff.comp_contMDiffOn (hu.mono ?_)
    intro x hx
    exact ⟨hsub hx.1, not_not.mp hx.2⟩
  have hlim : TendstoLocallyUniformlyOn (logDivisorCutoff v) (fun _ ↦ 1)
      atTop (q ⁻¹' (U ∩ range i)) := by
    refine tendstoLocallyUniformlyOn_logDivisorCutoff (hv.mono (preimage_mono inter_subset_left)) ?_
    intro x hx
    exact lt_of_le_of_ne (hnv x hx.1) (fun h ↦ (hzv x hx.1).mp h.symm hx.2)
  have hbU := hb.mono (preimage_mono hsub)
  have hmap : MapsTo b (i ⁻¹' U) (q ⁻¹' (U ∩ range i)) := by
    intro r hr
    change q (b r) ∈ U ∩ range i
    rw [hqb r (hsub hr)]
    exact ⟨hr, mem_range_self _⟩
  refine ⟨hv₁, hχ, ?_, ?_, hlim, fun k ↦ (hχ k).comp hbU (fun r hr ↦ (hmap hr).1),
    hlim.comp b hmap hbU.continuousOn⟩
  · intro k x hx
    exact logDivisorCutoff_mem_Icc k
      (eventually_nhdsSet_iff_forall.mp hv₁ x (subset_closure hx)).self_of_nhds
  · intro k
    exact exists_open_logDivisorCutoff_eq_zero (S := (range i)ᶜ) hq hU hv
      (fun x hx ↦ (hzv x hx.1).mpr hx.2) k

end LeanGeometry.Kahler
