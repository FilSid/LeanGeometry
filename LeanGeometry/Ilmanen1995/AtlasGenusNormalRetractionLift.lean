module

public import LeanGeometry.Ilmanen1995.AtlasGenusNormalRetractionChart
public import LeanGeometry.Ilmanen1995.AtlasGenusNormalBundleRetraction
public import LeanGeometry.Ilmanen1995.AtlasGenusPatchOverlap
public import LeanGeometry.Ilmanen1995.PunctureRemovalInteriorExcision
import all LeanGeometry.Ilmanen1995.AtlasGenusNormalRetractionChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1 Step 4: Interior Closed-Ball Excision and Unconditional Genus Transfer Closure

This file provides:
1. `exists_subsurface_excising_interior_closedBall`: excise a closed coordinate ball
   `closedBall c ρ` inside an interior coordinate chart of a compact smooth subsurface `S`,
   preserving `twiceEulerDefect` and fixing every point outside `e.symm '' ball c R`.
2. Assembly targets for the unconditional genus bounds (see below).
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

section InteriorClosedBallExcision

/-- Smooth (`C^∞`) radial `OpenPartialHomeomorph` on `E2` with source `{c}ᶜ`, equal to the
identity outside `ball c R`, and pushing `{r₀ ≤ ‖v - c‖}` strictly outside `closedBall c ρ`
whenever `0 < r₀ < ρ` and `4 * ρ < R`. -/
private theorem exists_radial_expansion_openPartialHomeomorph
    (c : E2) {r₀ ρ R : ℝ} (hr₀ : 0 < r₀) (hρ : r₀ < ρ) (hR : 4 * ρ < R) :
    ∃ g : OpenPartialHomeomorph E2 E2,
      g.source = {c}ᶜ ∧
      ContDiffOn ℝ ∞ g g.source ∧
      (∀ v : E2, R ≤ ‖v - c‖ → g v = v) ∧
      (∀ v : E2, r₀ ≤ ‖v - c‖ → ρ < ‖g v - c‖) ∧
      (∀ v : E2, v ≠ c → ‖v - c‖ < R → ‖g v - c‖ < R) ∧
      (∀ v : E2, v ≠ c → g v ≠ c) := by
  let A : ℝ := r₀ ^ 2
  let B : ℝ := R ^ 2
  have hA_pos : 0 < A := sq_pos_of_pos hr₀
  have hR_pos : 0 < R := by linarith
  have hB_gt : 16 * ρ ^ 2 < B := by dsimp [B]; nlinarith
  have hA_lt_B8 : A < B / 8 := by dsimp [A, B]; nlinarith
  let b : ContDiffBump (B / 2) :=
    { rIn := B / 4
      rOut := 3 * B / 8
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  have hb_smooth : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  have hb_cont : Continuous (b : ℝ → ℝ) := hb_smooth.continuous
  let h : ℝ → ℝ := fun t ↦ t + (1 / 2 : ℝ) * ∫ s in t..B, b s
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (1 - (1 / 2 : ℝ) * b t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ ↦ ∫ s in B..x, b s) (b t) t :=
      intervalIntegral.integral_hasDerivAt_right (hb_cont.intervalIntegrable _ _)
        (hb_cont.stronglyMeasurableAtFilter _ _) hb_cont.continuousAt
    have h2 : HasDerivAt (fun x : ℝ ↦ ∫ s in x..B, b s) (-b t) t := by
      have heq : (fun x : ℝ ↦ ∫ s in x..B, b s) = fun x : ℝ ↦ -(∫ s in B..x, b s) := by
        ext x; exact intervalIntegral.integral_symm B x
      rw [heq]; exact h1.neg
    have h3 : HasDerivAt (fun x : ℝ ↦ x + (1 / 2 : ℝ) * ∫ s in x..B, b s)
        (1 + (1 / 2 : ℝ) * (-b t)) t :=
      (hasDerivAt_id t).add (h2.const_mul (1 / 2 : ℝ))
    have h4 : (1 : ℝ) + (1 / 2 : ℝ) * (-b t) = 1 - (1 / 2 : ℝ) * b t := by ring
    rwa [h4] at h3
  have hh_deriv_eq : deriv h = fun t : ℝ ↦ 1 - (1 / 2 : ℝ) * b t := by
    ext t; exact (hh_deriv t).deriv
  have hh_deriv_pos : ∀ t : ℝ, (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) * b t := by
    intro t; linarith [b.le_one (x := t)]
  have hh_smooth : ContDiff ℝ ∞ h := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hh_deriv t).differentiableAt, ?_⟩
    rw [hh_deriv_eq]
    exact contDiff_const.sub (contDiff_const.mul hb_smooth)
  have hh_strictMono : StrictMono h :=
    strictMono_of_deriv_pos fun t ↦ by
      rw [hh_deriv_eq]; linarith [hh_deriv_pos t]
  have hh_id : ∀ t : ℝ, B ≤ t → h t = t := by
    intro t ht
    have hz : ∫ s in t..B, b s = 0 := by
      rw [intervalIntegral.integral_symm B t]
      have : ∫ s in B..t, b s = 0 := by
        have heq : EqOn (b : ℝ → ℝ) (fun _ ↦ (0 : ℝ)) (Set.uIcc B t) := by
          intro s hs
          rw [uIcc_of_le ht] at hs
          refine b.zero_of_le_dist ?_
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
          dsimp [b]; linarith [hs.1]
        rw [intervalIntegral.integral_congr heq]; simp
      simp [this]
    simp [h, hz]
  have hh_surj : Surjective h := by
    have hlow : ∀ t : ℝ, t ≤ 0 → h t = t + (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..B, b s := by
      intro t ht
      have hzero : ∫ s in t..(0 : ℝ), b s = 0 := by
        have heq : EqOn (b : ℝ → ℝ) (fun _ ↦ (0 : ℝ)) (Set.uIcc t 0) := by
          intro s hs
          rw [uIcc_of_le ht] at hs
          refine b.zero_of_le_dist ?_
          rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]
          dsimp [b]; linarith [hs.2]
        rw [intervalIntegral.integral_congr heq]; simp
      have hadd : ∫ s in t..B, b s = (∫ s in t..(0 : ℝ), b s) + ∫ s in (0 : ℝ)..B, b s :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hb_cont.intervalIntegrable _ _) (hb_cont.intervalIntegrable _ _)).symm
      simp [h, hadd, hzero]
    intro y
    let C0 : ℝ := (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..B, b s
    let a : ℝ := min 0 (y - C0)
    let d : ℝ := max B y
    have ha : h a ≤ y := by
      have ha0 : a ≤ 0 := min_le_left _ _
      rw [hlow a ha0]
      have hmin : a ≤ y - C0 := min_le_right _ _
      dsimp [C0] at hmin
      linarith
    have hd : y ≤ h d := by
      have hdB : B ≤ d := le_max_left _ _
      rw [hh_id d hdB]; exact le_max_right _ _
    have had : a ≤ d := by
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge (ha.trans hd) (hh_strictMono hlt)
    exact intermediate_value_Icc had hh_smooth.continuous.continuousOn ⟨ha, hd⟩
      |>.imp fun x hx ↦ hx.2
  let hmo : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective h hh_strictMono hh_surj
  let h_inv : ℝ → ℝ := hmo.symm
  have hh_inv_left : ∀ t : ℝ, h_inv (h t) = t := fun t ↦ hmo.symm_apply_apply t
  have hh_inv_right : ∀ s : ℝ, h (h_inv s) = s := fun s ↦ hmo.apply_symm_apply s
  have hh_inv_smooth : ContDiff ℝ ∞ h_inv := by
    rw [contDiff_iff_contDiffAt]
    intro s
    let t := h_inv s
    have hdt : deriv h t ≠ 0 := by
      rw [hh_deriv_eq]; linarith [hh_deriv_pos t]
    let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv h t) hdt)
    have hhs : HasStrictFDerivAt h (f' : ℝ →L[ℝ] ℝ) t := by
      have hd : HasStrictDerivAt h (deriv h t) t := by
        have hsd := hh_smooth.contDiffAt.hasStrictDerivAt (hh_deriv t) (by decide)
        exact hsd.congr_deriv (hh_deriv t).deriv.symm
      refine hd.hasStrictFDerivAt.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro x; simp [f']
    have hloc := hh_smooth.contDiffAt.to_localInverse (f' := f') hhs.hasFDerivAt (by decide)
    have hts : h t = s := hh_inv_right s
    have hev : h_inv =ᶠ[𝓝 s] hhs.localInverse h f' t := by
      rw [← hts]
      filter_upwards [hhs.eventually_right_inverse] with y hy
      calc h_inv y = h_inv (h (hhs.localInverse h f' t y)) := by rw [hy]
        _ = hhs.localInverse h f' t y := hh_inv_left _
    have hloc_s : ContDiffAt ℝ ∞ (hhs.localInverse h f' t) s := by rwa [hts] at hloc
    exact hloc_s.congr_of_eventuallyEq hev
  have hh_at_A : ρ ^ 2 < h A := by
    have hmid : ∫ s in (B / 4)..(3 * B / 4), b s = B / 2 := by
      have heq : EqOn (b : ℝ → ℝ) (fun _ ↦ (1 : ℝ)) (Set.uIcc (B / 4) (3 * B / 4)) := by
        intro s hs
        rw [uIcc_of_le (by linarith)] at hs
        refine b.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        dsimp [b]; constructor <;> linarith [hs.1, hs.2]
      rw [intervalIntegral.integral_congr heq]; simp; ring
    have hsplit : ∫ s in A..B, b s ≥ ∫ s in (B / 4)..(3 * B / 4), b s := by
      have h1 : ∫ s in A..B, b s = (∫ s in A..(B / 4), b s) +
          (∫ s in (B / 4)..(3 * B / 4), b s) + (∫ s in (3 * B / 4)..B, b s) := by
        rw [intervalIntegral.integral_add_adjacent_intervals
            (hb_cont.intervalIntegrable _ _) (hb_cont.intervalIntegrable _ _),
          intervalIntegral.integral_add_adjacent_intervals
            (hb_cont.intervalIntegrable _ _) (hb_cont.intervalIntegrable _ _)]
      have hnn1 : 0 ≤ ∫ s in A..(B / 4), b s :=
        intervalIntegral.integral_nonneg (by linarith) (fun s _ ↦ b.nonneg)
      have hnn2 : 0 ≤ ∫ s in (3 * B / 4)..B, b s :=
        intervalIntegral.integral_nonneg (by linarith) (fun s _ ↦ b.nonneg)
      linarith
    dsimp [h]; linarith
  have hh0_pos : 0 < h 0 := by
    have hpos : ∫ s in (B / 4)..(3 * B / 4), b s = B / 2 := by
      have heq : EqOn (b : ℝ → ℝ) (fun _ ↦ (1 : ℝ)) (Set.uIcc (B / 4) (3 * B / 4)) := by
        intro s hs
        rw [uIcc_of_le (by linarith)] at hs
        refine b.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        dsimp [b]; constructor <;> linarith [hs.1, hs.2]
      rw [intervalIntegral.integral_congr heq]; simp; ring
    have hsplit : ∫ s in (0 : ℝ)..B, b s ≥ ∫ s in (B / 4)..(3 * B / 4), b s := by
      have h1 : ∫ s in (0 : ℝ)..B, b s = (∫ s in (0 : ℝ)..(B / 4), b s) +
          (∫ s in (B / 4)..(3 * B / 4), b s) + (∫ s in (3 * B / 4)..B, b s) := by
        rw [intervalIntegral.integral_add_adjacent_intervals
            (hb_cont.intervalIntegrable _ _) (hb_cont.intervalIntegrable _ _),
          intervalIntegral.integral_add_adjacent_intervals
            (hb_cont.intervalIntegrable _ _) (hb_cont.intervalIntegrable _ _)]
      have hnn1 : 0 ≤ ∫ s in (0 : ℝ)..(B / 4), b s :=
        intervalIntegral.integral_nonneg (by linarith) (fun s _ ↦ b.nonneg)
      have hnn2 : 0 ≤ ∫ s in (3 * B / 4)..B, b s :=
        intervalIntegral.integral_nonneg (by linarith) (fun s _ ↦ b.nonneg)
      linarith
    dsimp [h]; linarith
  have hh_pos : ∀ t : ℝ, 0 < t → 0 < h t := fun t ht ↦ hh0_pos.trans (hh_strictMono ht)
  have hh_inv_pos : ∀ s : ℝ, h 0 < s → 0 < h_inv s := by
    intro s hs
    by_contra hle; push Not at hle
    have := hh_strictMono.monotone hle
    rw [hh_inv_right s] at this
    linarith
  let gFun : E2 → E2 := fun v ↦ c + (Real.sqrt (h (‖v - c‖ ^ 2)) / ‖v - c‖) • (v - c)
  let gInv : E2 → E2 := fun w ↦ c + (Real.sqrt (h_inv (‖w - c‖ ^ 2)) / ‖w - c‖) • (w - c)
  have hnorm_g : ∀ v : E2, v ≠ c → ‖gFun v - c‖ = Real.sqrt (h (‖v - c‖ ^ 2)) := by
    intro v hv
    have hn : 0 < ‖v - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
    simp only [gFun, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hn.le)]
    exact div_mul_cancel₀ _ hn.ne'
  have hnorm_ginv : ∀ w : E2, h 0 < ‖w - c‖ ^ 2 → ‖gInv w - c‖ = Real.sqrt (h_inv (‖w - c‖ ^ 2)) := by
    intro w hw
    have hn : 0 < ‖w - c‖ := by nlinarith [norm_nonneg (w - c)]
    simp only [gInv, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hn.le)]
    exact div_mul_cancel₀ _ hn.ne'
  let tgt : Set E2 := {w : E2 | h 0 < ‖w - c‖ ^ 2}
  have htgt_open : IsOpen tgt :=
    isOpen_lt continuous_const (((continuous_id.sub continuous_const).norm).pow 2)
  have hradial_smooth : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f →
      ∀ (S : Set E2), (∀ v ∈ S, v ≠ c ∧ 0 < f (‖v - c‖ ^ 2)) →
      ContDiffOn ℝ ∞ (fun v : E2 ↦ c + (Real.sqrt (f (‖v - c‖ ^ 2)) / ‖v - c‖) • (v - c)) S := by
    intro f hf S hS v hv
    obtain ⟨hne, hfpos⟩ := hS v hv
    have hn : 0 < ‖v - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hsq_smooth : ContDiffAt ℝ ∞ (fun w : E2 ↦ ‖w - c‖ ^ 2) v := by
      have : (fun w : E2 ↦ ‖w - c‖ ^ 2) = fun w ↦ inner ℝ (w - c) (w - c) := by
        ext w; exact (real_inner_self_eq_norm_sq _).symm
      rw [this]
      exact (contDiffAt_id.sub contDiffAt_const).inner ℝ (contDiffAt_id.sub contDiffAt_const)
    have hnorm_smooth : ContDiffAt ℝ ∞ (fun w : E2 ↦ ‖w - c‖) v := by
      have : (fun w : E2 ↦ ‖w - c‖) = fun w ↦ Real.sqrt (‖w - c‖ ^ 2) := by
        ext w; exact (Real.sqrt_sq (norm_nonneg _)).symm
      rw [this]
      exact hsq_smooth.sqrt (sq_pos_of_pos hn).ne'
    have hnum_smooth : ContDiffAt ℝ ∞ (fun w : E2 ↦ Real.sqrt (f (‖w - c‖ ^ 2))) v :=
      (hf.contDiffAt.comp v hsq_smooth).sqrt hfpos.ne'
    exact (contDiffAt_const.add
      ((hnum_smooth.div hnorm_smooth hn.ne').smul
        (contDiffAt_id.sub contDiffAt_const))).contDiffWithinAt
  have hgFun_smooth : ContDiffOn ℝ ∞ gFun {c}ᶜ :=
    hradial_smooth h hh_smooth {c}ᶜ fun v hv ↦
      ⟨hv, hh_pos _ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv)))⟩
  have hgInv_smooth : ContDiffOn ℝ ∞ gInv tgt :=
    hradial_smooth h_inv hh_inv_smooth tgt fun w hw ↦
      ⟨fun heq ↦ by
        have hw' : h 0 < ‖w - c‖ ^ 2 := hw
        rw [heq, sub_self, norm_zero] at hw'
        norm_num at hw'
        linarith,
       hh_inv_pos _ hw⟩
  let g : OpenPartialHomeomorph E2 E2 :=
    { toFun := gFun
      invFun := gInv
      source := {c}ᶜ
      target := tgt
      map_source' := fun v hv ↦ by
        have hn : 0 < ‖v - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
        change h 0 < ‖gFun v - c‖ ^ 2
        rw [hnorm_g v hv, Real.sq_sqrt (hh_pos _ (sq_pos_of_pos hn)).le]
        exact hh_strictMono (sq_pos_of_pos hn)
      map_target' := fun w hw ↦ by
        change gInv w ≠ c
        intro heq
        have hn := hnorm_ginv w hw
        rw [heq, sub_self, norm_zero] at hn
        have := Real.sqrt_pos.mpr (hh_inv_pos _ hw)
        linarith
      left_inv' := fun v hv ↦ by
        have hn : 0 < ‖v - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
        have hpos : 0 < h (‖v - c‖ ^ 2) := hh_pos _ (sq_pos_of_pos hn)
        have hng : ‖gFun v - c‖ = Real.sqrt (h (‖v - c‖ ^ 2)) := hnorm_g v hv
        have hsq : ‖gFun v - c‖ ^ 2 = h (‖v - c‖ ^ 2) := by
          rw [hng, Real.sq_sqrt hpos.le]
        have hsm : gFun v - c = (Real.sqrt (h (‖v - c‖ ^ 2)) / ‖v - c‖) • (v - c) := by
          simp [gFun]
        calc gInv (gFun v)
            = c + (Real.sqrt (h_inv (‖gFun v - c‖ ^ 2)) / ‖gFun v - c‖) • (gFun v - c) := rfl
          _ = c + (‖v - c‖ / Real.sqrt (h (‖v - c‖ ^ 2))) •
                ((Real.sqrt (h (‖v - c‖ ^ 2)) / ‖v - c‖) • (v - c)) := by
              rw [hsq, hh_inv_left, Real.sqrt_sq hn.le, hng, hsm]
          _ = v := by
              rw [smul_smul, div_mul_div_cancel₀ (Real.sqrt_ne_zero'.mpr hpos),
                div_self hn.ne', one_smul, add_sub_cancel]
      right_inv' := fun w hw ↦ by
        have hpos : 0 < h_inv (‖w - c‖ ^ 2) := hh_inv_pos _ hw
        have hn : 0 < ‖w - c‖ := by
          have hw' : h 0 < ‖w - c‖ ^ 2 := hw
          have : 0 < ‖w - c‖ ^ 2 := hh0_pos.trans hw'
          nlinarith [norm_nonneg (w - c)]
        have hng : ‖gInv w - c‖ = Real.sqrt (h_inv (‖w - c‖ ^ 2)) := hnorm_ginv w hw
        have hsq : ‖gInv w - c‖ ^ 2 = h_inv (‖w - c‖ ^ 2) := by
          rw [hng, Real.sq_sqrt hpos.le]
        have hsm : gInv w - c = (Real.sqrt (h_inv (‖w - c‖ ^ 2)) / ‖w - c‖) • (w - c) := by
          simp [gInv]
        calc gFun (gInv w)
            = c + (Real.sqrt (h (‖gInv w - c‖ ^ 2)) / ‖gInv w - c‖) • (gInv w - c) := rfl
          _ = c + (‖w - c‖ / Real.sqrt (h_inv (‖w - c‖ ^ 2))) •
                ((Real.sqrt (h_inv (‖w - c‖ ^ 2)) / ‖w - c‖) • (w - c)) := by
              rw [hsq, hh_inv_right, Real.sqrt_sq hn.le, hng, hsm]
          _ = w := by
              rw [smul_smul, div_mul_div_cancel₀ (Real.sqrt_ne_zero'.mpr hpos),
                div_self hn.ne', one_smul, add_sub_cancel]
      open_source := isOpen_compl_singleton
      open_target := htgt_open
      continuousOn_toFun := hgFun_smooth.continuousOn
      continuousOn_invFun := hgInv_smooth.continuousOn }
  refine ⟨g, rfl, hgFun_smooth, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hv_ne : v ≠ c := by intro heq; subst heq; simp at hv; linarith
    have hn : 0 < ‖v - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv_ne)
    have hB_le : B ≤ ‖v - c‖ ^ 2 := by dsimp [B]; nlinarith
    change gFun v = v
    simp only [gFun, hh_id _ hB_le, Real.sqrt_sq hn.le, div_self hn.ne', one_smul, add_sub_cancel]
  · intro v hv
    have hv_ne : v ≠ c := by intro heq; subst heq; simp at hv; linarith
    change ρ < ‖gFun v - c‖
    rw [hnorm_g v hv_ne]
    have hsq : A ≤ ‖v - c‖ ^ 2 := by dsimp [A]; nlinarith
    have hlt : ρ ^ 2 < h (‖v - c‖ ^ 2) := lt_of_lt_of_le hh_at_A (hh_strictMono.monotone hsq)
    calc ρ = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ < Real.sqrt (h (‖v - c‖ ^ 2)) := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  · intro v hv_ne hv_lt
    change ‖gFun v - c‖ < R
    rw [hnorm_g v hv_ne]
    have hsq : ‖v - c‖ ^ 2 < B := by dsimp [B]; nlinarith [norm_nonneg (v - c)]
    have hlt : h (‖v - c‖ ^ 2) < B := by
      have := hh_strictMono hsq
      rwa [hh_id B le_rfl] at this
    calc Real.sqrt (h (‖v - c‖ ^ 2)) < Real.sqrt B := Real.sqrt_lt_sqrt (hh_pos _ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv_ne)))).le hlt
      _ = R := Real.sqrt_sq hR_pos.le
  · intro v hv_ne hgc
    have hn : ‖gFun v - c‖ = Real.sqrt (h (‖v - c‖ ^ 2)) := hnorm_g v hv_ne
    have hgc' : gFun v = c := hgc
    rw [hgc', sub_self, norm_zero] at hn
    have hpos : 0 < h (‖v - c‖ ^ 2) := hh_pos _ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv_ne)))
    have := Real.sqrt_pos.mpr hpos
    linarith

private theorem exists_subsurface_of_smooth_openPartialHomeomorph_bdry
    {Y M : Type}
    [TopologicalSpace Y] [ChartedSpace Plane Y]
    [TopologicalSpace M] [ChartedSpace Plane M]
    (e : OpenPartialHomeomorph Y M)
    (he_smooth : ContMDiffOn IP IP ∞ e e.source)
    (S_Y : CompactSmoothSubsurface Y ∞)
    (hS_sub : S_Y.carrier ⊆ e.source) :
    ∃ S_M : CompactSmoothSubsurface M ∞,
      S_M.carrier = e '' S_Y.carrier ∧
      (∀ q ∈ S_Y.carrier \ S_Y.ambientBoundary, e q ∉ S_M.ambientBoundary) ∧
      S_Y.twiceEulerDefect = S_M.twiceEulerDefect := by
  let _ : ChartedSpace (EuclideanHalfSpace 2) S_Y.carrier := S_Y.atlas
  let _ : IsManifold (𝓡∂ 2) ∞ S_Y.carrier := S_Y.isManifold_carrier
  let carrierM : Set M := e '' S_Y.carrier
  have hcompM : IsCompact carrierM :=
    S_Y.isCompact_carrier.image_of_continuousOn (e.continuousOn.mono hS_sub)
  let eS_to : S_Y.carrier → carrierM := fun x ↦ ⟨e x.val, x.val, x.2, rfl⟩
  let eS_inv : carrierM → S_Y.carrier := fun y ↦
    ⟨e.symm y.val, by
      obtain ⟨x, hx, hxy⟩ := y.2
      have : e.symm y.val = x := by rw [← hxy, e.left_inv (hS_sub hx)]
      rwa [this]⟩
  have heS_cont : Continuous eS_to :=
    Continuous.subtype_mk
      ((e.continuousOn.mono hS_sub).comp_continuous continuous_subtype_val (fun x ↦ x.2)) _
  have hcarrierM_sub : carrierM ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩; exact e.map_source (hS_sub hx)
  have heS_inv_cont : Continuous eS_inv :=
    Continuous.subtype_mk
      ((e.continuousOn_symm.mono hcarrierM_sub).comp_continuous continuous_subtype_val
        (fun y ↦ y.2)) _
  let eS : S_Y.carrier ≃ₜ carrierM :=
    { toFun := eS_to
      invFun := eS_inv
      left_inv := fun x ↦ Subtype.ext (e.left_inv (hS_sub x.2))
      right_inv := fun y ↦ Subtype.ext (e.right_inv (hcarrierM_sub y.2))
      continuous_toFun := heS_cont
      continuous_invFun := heS_inv_cont }
  let pushChart (c : OpenPartialHomeomorph S_Y.carrier (EuclideanHalfSpace 2)) :
      OpenPartialHomeomorph carrierM (EuclideanHalfSpace 2) :=
    eS.symm.toOpenPartialHomeomorph.trans c
  let atlasM : ChartedSpace (EuclideanHalfSpace 2) carrierM :=
    { atlas := pushChart '' atlas (EuclideanHalfSpace 2) S_Y.carrier
      chartAt := fun y ↦ pushChart (chartAt (EuclideanHalfSpace 2) (eS.symm y))
      mem_chart_source := fun y ↦ ⟨trivial, mem_chart_source _ _⟩
      chart_mem_atlas := fun y ↦
        ⟨chartAt (EuclideanHalfSpace 2) (eS.symm y), chart_mem_atlas _ _, rfl⟩ }
  have htrans_eq : ∀ c₁ c₂ : OpenPartialHomeomorph S_Y.carrier (EuclideanHalfSpace 2),
      (pushChart c₁).symm.trans (pushChart c₂) = c₁.symm.trans c₂ := by
    intro c₁ c₂
    apply OpenPartialHomeomorph.toPartialEquiv_injective
    apply PartialEquiv.ext
    · intro w; change c₂ (eS.symm (eS (c₁.symm w))) = c₂ (c₁.symm w); simp
    · intro w; change c₁ (eS.symm (eS (c₂.symm w))) = c₁ (c₂.symm w); simp
    · ext w; simp [pushChart]
  have hM_hasGroupoid : letI := atlasM
      HasGroupoid carrierM (contDiffGroupoid ∞ (𝓡∂ 2)) := by
    let := atlasM
    refine ⟨?_⟩
    rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    rw [htrans_eq c₁ c₂]
    exact (contDiffGroupoid ∞ (𝓡∂ 2)).compatible hc₁ hc₂
  have hM_isManifold : letI := atlasM; IsManifold (𝓡∂ 2) ∞ carrierM :=
    let := atlasM; let := hM_hasGroupoid; IsManifold.mk
  have heS_symm_smooth : letI := atlasM; ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ eS.symm := by
    let := atlasM; let := hM_isManifold
    intro y
    rw [contMDiffAt_iff]
    refine ⟨eS.symm.continuous.continuousAt, ?_⟩
    let cy := chartAt (EuclideanHalfSpace 2) (eS.symm y)
    have hch : chartAt (EuclideanHalfSpace 2) y = pushChart cy := rfl
    have heq_on : ∀ z ∈ (extChartAt (𝓡∂ 2) y).target,
        (extChartAt (𝓡∂ 2) (eS.symm y) ∘ eS.symm ∘ (extChartAt (𝓡∂ 2) y).symm) z = z := by
      intro z hz
      rw [extChartAt_target] at hz
      have hcy : (𝓡∂ 2).symm z ∈ cy.target := by simpa [hch, pushChart] using hz.1
      simp only [Function.comp_apply, extChartAt_coe, extChartAt_coe_symm, hch, pushChart]
      change (𝓡∂ 2) (cy (eS.symm (eS (cy.symm ((𝓡∂ 2).symm z))))) = z
      rw [eS.symm_apply_apply, cy.right_inv hcy, (𝓡∂ 2).right_inv hz.2]
    have hy_mem : extChartAt (𝓡∂ 2) y y ∈ (extChartAt (𝓡∂ 2) y).target :=
      (extChartAt (𝓡∂ 2) y).map_source (mem_extChartAt_source y)
    refine contDiffWithinAt_id.congr_of_eventuallyEq
      (Filter.eventually_of_mem (extChartAt_target_mem_nhdsWithin y) fun z hz ↦ heq_on z hz)
      (heq_on _ hy_mem)
  have hM_incl_smooth : letI := atlasM
      ContMDiff (𝓡∂ 2) IP ∞ (Subtype.val : carrierM → M) := by
    let := atlasM; let := hM_isManifold
    intro y
    have hcomp : (Subtype.val : carrierM → M) = e ∘ (Subtype.val : S_Y.carrier → Y) ∘ eS.symm := by
      ext z; change z.val = e (e.symm z.val); exact (e.right_inv (hcarrierM_sub z.2)).symm
    rw [hcomp]
    have he_at : ContMDiffAt IP IP ∞ e (eS.symm y).val :=
      he_smooth.contMDiffAt (e.open_source.mem_nhds (hS_sub (eS.symm y).2))
    exact he_at.comp y ((S_Y.smooth_inclusion (eS.symm y)).comp y (heS_symm_smooth y))
  have hBdry_iff : letI := atlasM
      ∀ p : S_Y.carrier, eS p ∈ (𝓡∂ 2).boundary carrierM ↔ p ∈ (𝓡∂ 2).boundary S_Y.carrier := by
    let := atlasM
    intro p
    change (𝓡∂ 2).IsBoundaryPoint (eS p) ↔ (𝓡∂ 2).IsBoundaryPoint p
    let c := chartAt (EuclideanHalfSpace 2) p
    have hp_src : p ∈ c.source := mem_chart_source _ p
    have hsrc : eS p ∈ (pushChart c).source := ⟨trivial, by simpa using hp_src⟩
    rw [OpenPartialHomeomorph.isBoundaryPoint_iff_mem_frontier_range (I := 𝓡∂ 2) (e := pushChart c) hsrc,
      c.isBoundaryPoint_iff_mem_frontier_range (I := 𝓡∂ 2) hp_src]
    have hval : (pushChart c) (eS p) = c p := by
      change c (eS.symm (eS p)) = c p
      rw [eS.symm_apply_apply]
    rw [hval]
  have hM_locConn : letI := atlasM; LocallyConnectedSpace ((𝓡∂ 2).boundary carrierM) := by
    let := atlasM
    let eB : (𝓡∂ 2).boundary S_Y.carrier ≃ₜ (𝓡∂ 2).boundary carrierM :=
      { toFun := fun b ↦ ⟨eS b.val, (hBdry_iff b.val).mpr b.2⟩
        invFun := fun b ↦ ⟨eS.symm b.val, (hBdry_iff (eS.symm b.val)).mp (by simp)⟩
        left_inv := fun b ↦ Subtype.ext (eS.symm_apply_apply b.val)
        right_inv := fun b ↦ Subtype.ext (eS.apply_symm_apply b.val)
        continuous_toFun := (eS.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (eS.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
    have : LocallyConnectedSpace ((𝓡∂ 2).boundary S_Y.carrier) := S_Y.locallyConnected_boundary
    exact eB.symm.isOpenEmbedding.locallyConnectedSpace
  have hbdry_aux : letI := atlasM
      ∀ q ∈ S_Y.carrier \ S_Y.ambientBoundary,
        e q ∉ Subtype.val '' (𝓡∂ 2).boundary carrierM := by
    let := atlasM
    rintro q hq ⟨b, hb, hbeq⟩
    have hbeq' : b = eS ⟨q, hq.1⟩ := Subtype.ext hbeq
    have hqb : (⟨q, hq.1⟩ : S_Y.carrier) ∈ (𝓡∂ 2).boundary S_Y.carrier :=
      (hBdry_iff ⟨q, hq.1⟩).mp (hbeq' ▸ hb)
    exact hq.2 ⟨⟨q, hq.1⟩, hqb, rfl⟩
  let S_M : CompactSmoothSubsurface M ∞ :=
    { carrier := carrierM
      isCompact_carrier := hcompM
      atlas := atlasM
      isManifold_carrier := hM_isManifold
      smooth_inclusion := hM_incl_smooth
      locallyConnected_boundary := hM_locConn }
  exact ⟨S_M, rfl, hbdry_aux,
    twiceEulerDefect_eq_of_boundary_preserving_homeomorph S_Y S_M eS hBdry_iff⟩

/-- **Interior closed-ball excision on a compact smooth subsurface**:
given a smooth `OpenPartialHomeomorph` `e : OpenPartialHomeomorph Y E2` mapping an open subset
of `S.carrier \ S.ambientBoundary` onto a set containing `ball c R` (with `0 < ρ` and `4 * ρ < R`),
there exists a compact smooth subsurface `S' : CompactSmoothSubsurface Y ∞` with
`S'.carrier ⊆ S.carrier \ (e.symm '' closedBall c ρ)`, `S'.twiceEulerDefect = S.twiceEulerDefect`,
and preserving every point of `avoid` (when `avoid` is finite and disjoint from `e.symm '' ball c R`). -/
public theorem exists_subsurface_excising_interior_closedBall
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace Plane Y] [IsManifold IP ∞ Y]
    (S : CompactSmoothSubsurface Y ∞)
    (e : OpenPartialHomeomorph Y E2)
    (he_smooth : ContMDiffOn IP 𝓘(ℝ, E2) ∞ e e.source)
    (he_symm_smooth : ContMDiffOn 𝓘(ℝ, E2) IP ∞ e.symm e.target)
    {c : E2} {ρ R : ℝ} (hρ : 0 < ρ) (hR : 4 * ρ < R)
    (hball_sub : Metric.ball c R ⊆ e.target)
    (himg_sub : e.symm '' Metric.ball c R ⊆ S.carrier \ S.ambientBoundary)
    (avoid : Finset Y)
    (havoid_disj : ∀ q ∈ avoid, q ∉ e.symm '' Metric.ball c R) :
    ∃ S' : CompactSmoothSubsurface Y ∞,
      S'.carrier ⊆ S.carrier \ (e.symm '' Metric.closedBall c ρ) ∧
      (∀ q ∈ avoid, q ∈ S.carrier \ S.ambientBoundary → q ∈ S'.carrier \ S'.ambientBoundary) ∧
      S'.twiceEulerDefect = S.twiceEulerDefect := by
  classical
  have hR_pos : 0 < R := by linarith
  have hc_tgt : c ∈ e.target := hball_sub (Metric.mem_ball_self hR_pos)
  let p : Y := e.symm c
  have hp_int : p ∈ S.carrier \ S.ambientBoundary := himg_sub ⟨c, Metric.mem_ball_self hR_pos, rfl⟩
  have hp_avoid : p ∉ avoid := fun hm ↦ havoid_disj p hm ⟨c, Metric.mem_ball_self hR_pos, rfl⟩
  -- Step A: excise a tiny open disk around the single interior point `p`.
  obtain ⟨S₁, hS₁_sub, hS₁_av, hS₁_def⟩ :=
    exists_subsurface_excising_interior_point S p hp_int avoid hp_avoid
  -- Step B: find `r₀ ∈ (0, ρ)` so `S₁.carrier` misses `e.symm '' closedBall c r₀`.
  have hp_not_S₁ : p ∉ S₁.carrier := fun hm ↦ (hS₁_sub hm).2 rfl
  have hnhd_c : ∀ᶠ v in 𝓝 c, v ∈ Metric.ball c R ∧ e.symm v ∉ S₁.carrier := by
    have hcont : ContinuousAt e.symm c :=
      e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hc_tgt)
    exact Filter.inter_mem (Metric.ball_mem_nhds c hR_pos)
      (hcont.preimage_mem_nhds (S₁.isCompact_carrier.isClosed.isOpen_compl.mem_nhds hp_not_S₁))
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.eventually_nhds_iff.mp hnhd_c
  let r₀ : ℝ := min (ρ / 2) (δ₀ / 2)
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_lt_ρ : r₀ < ρ := (min_le_left _ _).trans_lt (by linarith)
  have hS₁_ge : ∀ y ∈ S₁.carrier, y ∈ e.source → r₀ ≤ ‖e y - c‖ := by
    intro y hyS₁ hysrc
    by_contra hlt; push Not at hlt
    have hdist : dist (e y) c < δ₀ := by
      rw [dist_eq_norm]; exact hlt.trans_le ((min_le_right _ _).trans (by linarith))
    have hnot := (hδ₀_sub hdist).2
    rw [e.left_inv hysrc] at hnot
    exact hnot hyS₁
  -- Step C: smooth radial expansion on `{c}ᶜ`, identity outside `ball c R_in` (`4 * ρ < R_in < R`).
  let R_in : ℝ := (4 * ρ + R) / 2
  have hR_in_gt : 4 * ρ < R_in := by dsimp [R_in]; linarith
  have hR_in_lt : R_in < R := by dsimp [R_in]; linarith
  obtain ⟨g, hg_src, hg_smooth, hg_id, hg_push, hg_ball, hg_ne⟩ :=
    exists_radial_expansion_openPartialHomeomorph c hr₀_pos hr₀_lt_ρ hR_in_gt
  -- Step D: glue `e.symm ∘ g ∘ e` on `e.symm '' (ball c R \ {c})` with `id` outside `e.symm '' closedBall c R_in`.
  let U_in : Set Y := e.symm '' (Metric.ball c R \ {c})
  let U_out : Set Y := (e.symm '' Metric.closedBall c R_in)ᶜ
  let V_open : Set Y := {p}ᶜ
  have hU_in_open : IsOpen U_in := by
    have heq : U_in = e.source ∩ e ⁻¹' (Metric.ball c R \ {c}) := by
      ext y; constructor
      · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
        exact ⟨e.map_target (hball_sub hv1), by
          change e (e.symm v) ∈ Metric.ball c R \ {c}
          rw [e.right_inv (hball_sub hv1)]; exact ⟨hv1, hv2⟩⟩
      · rintro ⟨hy1, hy2⟩
        exact ⟨e y, hy2, e.left_inv hy1⟩
    rw [heq]
    exact e.continuousOn.isOpen_inter_preimage e.open_source
      (Metric.isOpen_ball.sdiff isClosed_singleton)
  have hU_out_open : IsOpen U_out :=
    ((isCompact_closedBall c R_in).image_of_continuousOn
      (e.continuousOn_symm.mono ((Metric.closedBall_subset_ball hR_in_lt).trans hball_sub))).isClosed.isOpen_compl
  have hU_in_sub_V : U_in ⊆ V_open := by
    rintro _ ⟨v, ⟨hv1, hvne⟩, rfl⟩ heq
    exact hvne (by
      have := congrArg e heq
      rwa [e.right_inv (hball_sub hv1), e.right_inv hc_tgt] at this)
  have hcov : V_open = U_in ∪ U_out := by
    ext y; constructor
    · intro hyp
      by_cases hm : y ∈ e.symm '' Metric.closedBall c R_in
      · obtain ⟨v, hv, rfl⟩ := hm
        have hvb : v ∈ Metric.ball c R := Metric.closedBall_subset_ball hR_in_lt hv
        exact Or.inl ⟨v, ⟨hvb, fun heq ↦ hyp (by rw [show v = c from heq]; rfl)⟩, rfl⟩
      · exact Or.inr hm
    · rintro (hi | ho)
      · exact hU_in_sub_V hi
      · intro heq; subst heq
        exact ho ⟨c, Metric.mem_closedBall_self (by linarith), rfl⟩
  let Φ : Y → Y := fun y ↦ if y ∈ U_in then e.symm (g (e y)) else y
  have hΦ_in : ∀ y ∈ U_in, Φ y = e.symm (g (e y)) := fun y hy ↦ by simp [Φ, hy]
  have hΦ_out : ∀ y ∈ U_out, Φ y = y := by
    intro y hy
    by_cases hin : y ∈ U_in
    · rw [hΦ_in y hin]
      obtain ⟨v, ⟨hvb, _⟩, rfl⟩ := hin
      have hge : R_in ≤ ‖v - c‖ := by
        by_contra hlt; push Not at hlt
        exact hy ⟨v, Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt.le), rfl⟩
      rw [e.right_inv (hball_sub hvb), hg_id v hge]
    · simp [Φ, hin]
  have hΦ_maps : ∀ y ∈ U_in, g (e y) ∈ Metric.ball c R \ {c} := by
    rintro _ ⟨v, ⟨hvb, hvne⟩, rfl⟩
    rw [e.right_inv (hball_sub hvb)]
    have hlt : ‖v - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hvb
    refine ⟨?_, hg_ne v hvne⟩
    by_cases hRle : R_in ≤ ‖v - c‖
    · rwa [hg_id v hRle]
    · push Not at hRle
      exact Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact (hg_ball v hvne hRle).trans hR_in_lt)
  have hΦ_smooth : ContMDiffOn IP IP ∞ Φ V_open := by
    intro y hy
    rw [hcov] at hy
    rcases hy with hin | hout
    · have hhe : Φ =ᶠ[𝓝 y] fun z ↦ e.symm (g (e z)) := by
        filter_upwards [hU_in_open.mem_nhds hin] with z hz
        exact hΦ_in z hz
      obtain ⟨v, ⟨hvb, hvne⟩, rfl⟩ := hin
      have hsrc : e.symm v ∈ e.source := e.map_target (hball_sub hvb)
      have hge : e (e.symm v) = v := e.right_inv (hball_sub hvb)
      have hgv_tgt : g (e (e.symm v)) ∈ e.target :=
        hball_sub (hΦ_maps (e.symm v) ⟨v, ⟨hvb, hvne⟩, rfl⟩).1
      have h1 : ContMDiffAt IP 𝓘(ℝ, E2) ∞ e (e.symm v) :=
        he_smooth.contMDiffAt (e.open_source.mem_nhds hsrc)
      have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g (e (e.symm v)) :=
        (hg_smooth.contDiffAt (g.open_source.mem_nhds (by rw [hg_src, hge]; exact hvne))).contMDiffAt
      have h3 : ContMDiffAt 𝓘(ℝ, E2) IP ∞ e.symm (g (e (e.symm v))) :=
        he_symm_smooth.contMDiffAt (e.open_target.mem_nhds hgv_tgt)
      exact ((h3.comp (e.symm v) (h2.comp (e.symm v) h1)).congr_of_eventuallyEq hhe).contMDiffWithinAt
    · have hhe : Φ =ᶠ[𝓝 y] id := by
        filter_upwards [hU_out_open.mem_nhds hout] with z hz
        exact hΦ_out z hz
      exact (contMDiffAt_id.congr_of_eventuallyEq hhe).contMDiffWithinAt
  have hΦ_inj : InjOn Φ V_open := by
    intro y₁ hy₁ y₂ hy₂ hxy
    have h₁_in : ∀ y ∈ U_in, Φ y ∈ U_in := fun y hy ↦ ⟨g (e y), hΦ_maps y hy, (hΦ_in y hy).symm⟩
    by_cases h1 : y₁ ∈ U_in
    · by_cases h2 : y₂ ∈ U_in
      · rw [hΦ_in y₁ h1, hΦ_in y₂ h2] at hxy
        obtain ⟨v₁, ⟨hv₁b, hv₁ne⟩, rfl⟩ := h1
        obtain ⟨v₂, ⟨hv₂b, hv₂ne⟩, rfl⟩ := h2
        rw [e.right_inv (hball_sub hv₁b), e.right_inv (hball_sub hv₂b)] at hxy
        have hgv₁ : g v₁ ∈ e.target := by
          have hm := hΦ_maps (e.symm v₁) ⟨v₁, ⟨hv₁b, hv₁ne⟩, rfl⟩
          rw [e.right_inv (hball_sub hv₁b)] at hm
          exact hball_sub hm.1
        have hgv₂ : g v₂ ∈ e.target := by
          have hm := hΦ_maps (e.symm v₂) ⟨v₂, ⟨hv₂b, hv₂ne⟩, rfl⟩
          rw [e.right_inv (hball_sub hv₂b)] at hm
          exact hball_sub hm.1
        have hg_eq : g v₁ = g v₂ := by
          have := congrArg e hxy
          rwa [e.right_inv hgv₁, e.right_inv hgv₂] at this
        have hv_eq : v₁ = v₂ := g.injOn (by rw [hg_src]; exact hv₁ne) (by rw [hg_src]; exact hv₂ne) hg_eq
        rw [hv_eq]
      · have h2out : y₂ ∈ U_out := (hcov ▸ hy₂).resolve_left h2
        rw [hΦ_out y₂ h2out] at hxy
        have hy₂_in : y₂ ∈ U_in := hxy ▸ h₁_in y₁ h1
        exact (h2 hy₂_in).elim
    · have h1out : y₁ ∈ U_out := (hcov ▸ hy₁).resolve_left h1
      rw [hΦ_out y₁ h1out] at hxy
      by_cases h2 : y₂ ∈ U_in
      · have hy₁_in : y₁ ∈ U_in := hxy.symm ▸ h₁_in y₂ h2
        exact (h1 hy₁_in).elim
      · have h2out : y₂ ∈ U_out := (hcov ▸ hy₂).resolve_left h2
        rwa [hΦ_out y₂ h2out] at hxy
  have hΦ_loc : ∀ y ∈ V_open, ∃ e_y : OpenPartialHomeomorph Y Y,
      y ∈ e_y.source ∧ e_y.source ⊆ V_open ∧ EqOn e_y Φ e_y.source := by
    intro y hy
    rw [hcov] at hy
    rcases hy with hin | hout
    · let e_loc : OpenPartialHomeomorph Y Y :=
        (e.restrOpen (e.source ∩ e ⁻¹' (Metric.ball c R \ {c}))
          (e.continuousOn.isOpen_inter_preimage e.open_source
            (Metric.isOpen_ball.sdiff isClosed_singleton))).trans
          (g.trans e.symm)
      refine ⟨e_loc, ?_, ?_, ?_⟩
      · obtain ⟨v, ⟨hvb, hvne⟩, rfl⟩ := hin
        have hsrc : e.symm v ∈ e.source := e.map_target (hball_sub hvb)
        have hge : e (e.symm v) = v := e.right_inv (hball_sub hvb)
        refine ⟨⟨hsrc, hsrc, ?_⟩, ?_, ?_⟩
        · change e (e.symm v) ∈ Metric.ball c R \ {c}; rw [hge]; exact ⟨hvb, hvne⟩
        · change e (e.symm v) ∈ g.source; rw [hge, hg_src]; exact hvne
        · change g (e (e.symm v)) ∈ e.target
          exact hball_sub (hΦ_maps (e.symm v) ⟨v, ⟨hvb, hvne⟩, rfl⟩).1
      · intro z hz
        have hz_in : z ∈ U_in := ⟨e z, hz.1.2.2, e.left_inv hz.1.1⟩
        exact hU_in_sub_V hz_in
      · intro z hz
        have hz_in : z ∈ U_in := ⟨e z, hz.1.2.2, e.left_inv hz.1.1⟩
        exact (hΦ_in z hz_in).symm
    · refine ⟨(OpenPartialHomeomorph.refl Y).restrOpen (V_open ∩ U_out)
        (isOpen_compl_singleton.inter hU_out_open), ?_, ?_, ?_⟩
      · exact ⟨trivial, (hcov ▸ Or.inr hout), hout⟩
      · intro z hz; exact hz.2.1
      · intro z hz; exact (hΦ_out z hz.2.2).symm
  -- Step E: glue into a global smooth `OpenPartialHomeomorph` and push `S₁` forward!
  have hS₁_sub_V : S₁.carrier ⊆ V_open := fun y hy heq ↦ hp_not_S₁ (heq ▸ hy)
  by_cases hne : S₁.carrier.Nonempty
  · obtain ⟨e_glob, he_src, he_eq, he_glob_smooth⟩ :=
      exists_smooth_openPartialHomeomorph_of_local_diffeo isOpen_compl_singleton
        (hne.mono hS₁_sub_V) hΦ_smooth hΦ_inj hΦ_loc
    obtain ⟨S', hS'_car, hS'_bdry, hS'_def⟩ :=
      exists_subsurface_of_smooth_openPartialHomeomorph_bdry e_glob he_glob_smooth S₁
        (he_src.symm ▸ hS₁_sub_V)
    have hEqOn : ∀ y ∈ S₁.carrier, e_glob y = Φ y := fun y hy ↦ he_eq (hS₁_sub_V hy)
    refine ⟨S', ?_, ?_, hS'_def.symm.trans hS₁_def.symm⟩
    · intro z hz
      rw [hS'_car] at hz
      obtain ⟨y, hyS₁, rfl⟩ := hz
      rw [hEqOn y hyS₁]
      by_cases hin : y ∈ U_in
      · rw [hΦ_in y hin]
        have hgy_in : g (e y) ∈ Metric.ball c R \ {c} := hΦ_maps y hin
        refine ⟨(himg_sub ⟨g (e y), hgy_in.1, rfl⟩).1, ?_⟩
        rintro ⟨w, hw, hwe⟩
        have hge : g (e y) = w := by
          have := congrArg e hwe.symm
          rwa [e.right_inv (hball_sub hgy_in.1),
            e.right_inv (hball_sub (Metric.closedBall_subset_ball (by linarith) hw))] at this
        have hsrc : y ∈ e.source := by
          obtain ⟨v, ⟨hvb, _⟩, rfl⟩ := hin; exact e.map_target (hball_sub hvb)
        have hgt : ρ < ‖g (e y) - c‖ := hg_push (e y) (hS₁_ge y hyS₁ hsrc)
        have hle : ‖w - c‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
        rw [hge] at hgt
        linarith
      · have hout : y ∈ U_out := (hcov ▸ hS₁_sub_V hyS₁).resolve_left hin
        rw [hΦ_out y hout]
        refine ⟨(hS₁_sub hyS₁).1, ?_⟩
        rintro ⟨w, hw, rfl⟩
        exact hout ⟨w, Metric.closedBall_subset_closedBall (by linarith) hw, rfl⟩
    · intro q hq_av hq_int
      have hq_S₁ : q ∈ S₁.carrier \ S₁.ambientBoundary := hS₁_av q hq_av hq_int
      have hq_out : q ∈ U_out := fun hm ↦
        havoid_disj q hq_av (let ⟨v, hv, hve⟩ := hm; ⟨v, Metric.closedBall_subset_ball hR_in_lt hv, hve⟩)
      have hq_eq : e_glob q = q := by rw [hEqOn q hq_S₁.1, hΦ_out q hq_out]
      refine ⟨?_, ?_⟩
      · rw [hS'_car]; exact ⟨q, hq_S₁.1, hq_eq⟩
      · have := hS'_bdry q hq_S₁
        rwa [hq_eq] at this
  · rw [not_nonempty_iff_eq_empty] at hne
    refine ⟨S₁, ?_, ?_, hS₁_def.symm⟩
    · rw [hne]; exact empty_subset _
    · intro q hq_av hq_int
      exact hS₁_av q hq_av hq_int

end InteriorClosedBallExcision

end LeanGeometry.Ilmanen1995
