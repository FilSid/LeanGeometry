module

public import LeanGeometry.GMT.QValued.DLSComplexPolarParts
import LeanGeometry.GMT.QValued.DLSTraceBall
import LeanGeometry.GMT.QValued.HirschRetraction
import Mathlib.Tactic.Linarith

/-! # A planar filling with the estimate (3.27)

For a Sobolev loop h let c be its mean. The map c + r (h(t) - c) has
the given trace. The sharp periodic Wirtinger inequality gives the same
upper bound as the harmonic competitor used by DLS in Proposition 3.10.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TauCeti TopologicalSpace
open scoped Topology ENNReal
attribute [local instance] matchingMetric

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))
local notation "𝔻" => (ball (0:ℂ) 1)
local notation "𝔹" => (ball (0:Source 2) 1)
local notation "Ω" => (dlsUnitBall (Source 2))

variable {n : ℕ} {h : ℝ → Source n}

theorem dlsInteriorDensity_le_nhds {m : ℕ} (U : Opens (Source m)) (x : Source m) :
    dlsInteriorDensity U x ≤ 𝓝 x := by
  intro s hs
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hs
  let w := (ball x r)ᶜ.indicator (fun _ => (1:ℝ))
  refine ⟨w,fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _,?_,?_,?_⟩
  · intro ρ _
    have hfin : volume (ball x ρ ∩ (U : Set (Source m))) ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
    exact (integrableOn_const hfin).indicator measurableSet_ball.compl
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr)] with ρ hρ
    rw [average_eq,integral_eq_zero_of_ae,smul_zero]
    filter_upwards [ae_restrict_mem (measurableSet_ball.inter U.isOpen.measurableSet)] with y hy
    exact indicator_of_notMem (notMem_compl_iff.mpr (ball_subset_ball (le_of_lt hρ) hy.1)) _
  · intro y _ hy
    apply hs
    by_contra h
    rw [show w y = 1 from indicator_of_mem h _] at hy
    exact lt_irrefl _ hy

private theorem ae_slit_neg :
    ∀ᵐ x ∂dlsBoundaryMeasure Ω, -dlsPlane.symm x ∈ Complex.slitPlane := by
  let : NullSingletonClass (μH[1] : Measure (Source 2)) :=
    Measure.nullSingletonClass_hausdorff _ zero_lt_one
  have hν : dlsBoundaryMeasure Ω = (μH[1]).restrict (sphere (0:Source 2) 1) := by
    change (μH[(2:ℕ)- (1:ℝ)]).restrict (frontier 𝔹) = _
    rw [frontier_ball _ one_ne_zero]
    norm_num
  rw [hν]
  have hne : ∀ᵐ x ∂(μH[1] : Measure (Source 2)), x ≠ dlsPlane 1 := by simp [ae_iff]
  filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet,ae_restrict_of_ae hne] with x hx hn
  rw [mem_sphere,dist_zero_right] at hx
  have hz : ‖-dlsPlane.symm x‖ = 1 := by rw [norm_neg,dlsPlane.symm.norm_map,hx]
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨?_,norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)⟩
  intro he
  have hu := Complex.norm_mul_exp_arg_mul_I (-dlsPlane.symm x)
  rw [hz,he,Complex.exp_pi_mul_I,Complex.ofReal_one,one_mul,neg_inj] at hu
  exact hn (dlsPlane.symm.injective (by rw [dlsPlane.symm_apply_apply,hu]))

/-- Radial filling of a loop, centered at the mean. -/
@[expose] def dlsLoopFill (h : ℝ → Source n) (z : ℂ) :=
  dlsLoopMean h + dlsRadial (fun t => h t - dlsLoopMean h) z

theorem dlsLoopFill_boundary (hp : h 𝓛 = h 0) {t : ℝ} (ht : t ∈ 𝓘) :
    dlsLoopFill h (dlsPhase t) = h t := by
  have he (x : ℝ) (hx : x ∈ Ioc 0 𝓛) : dlsLoopFill h (dlsPhase x) = h x := by
    have h₁ := dlsRadial_phase (h := fun t => h t - dlsLoopMean h) zero_lt_one hx
    rw [Complex.ofReal_one,one_mul,one_smul] at h₁
    rw [dlsLoopFill,h₁,add_sub_cancel]
  rcases ht.1.eq_or_lt with h0|h0
  · subst t
    have h₁ := he 𝓛 ⟨by positivity,le_rfl⟩
    rwa [dlsPhase_period,hp,← dlsPhase_zero] at h₁
  exact he _ ⟨h0,ht.2⟩

theorem dlsLoopFill_continuousAt (hh : AbsolutelyContinuousOnInterval h 0 𝓛)
    {z : ℂ} (hz : -z ∈ Complex.slitPlane) : ContinuousAt (dlsLoopFill h) z := by
  have hc := hh.continuousOn
  rw [uIcc_of_le (show 0 ≤ 𝓛 by positivity)] at hc
  have ha : ContinuousAt dlsAngle z :=
    ((Complex.continuousAt_arg hz).comp (continuousAt_id.neg)).add continuousAt_const
  have ht : ContinuousAt (h ∘ dlsAngle) z :=
    (hc _ (Ioc_subset_Icc_self (dlsAngle_mem z))).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ha,Eventually.of_forall fun w =>
        Ioc_subset_Icc_self (dlsAngle_mem w)⟩)
  exact continuousAt_const.add (continuous_norm.continuousAt.smul (ht.sub continuousAt_const))

/-- The estimate required of each single-valued competitor in (3.27). -/
theorem dlsLoopFill_gradient (hh : AbsolutelyContinuousOnInterval h 0 𝓛)
    (hp : h 𝓛 = h 0) (hd : MemLp (deriv h) 2 (volume.restrict 𝓘)) :
    ∃ A, DLSBallGradient (dlsLoopFill h) A ∧
      (∫ z in 𝔻, dlsPlaneDensity (A z)) ≤ ∫ t in 𝓘, ‖deriv h t‖^2 := by
  let u (t : ℝ) := h t - dlsLoopMean h
  have hu : AbsolutelyContinuousOnInterval u 0 𝓛 :=
    hh.sub ((contDiff_const (c := dlsLoopMean h)).contDiffOn.absolutelyContinuousOnInterval)
  have he : deriv u = deriv h := funext fun _ => deriv_sub_const _
  have hd' : MemLp (deriv u) 2 (volume.restrict 𝓘) := he.symm ▸ hd
  have hr := dlsRadial_gradient hu (by simp only [u,hp]) hd'
  refine ⟨dlsRadialFrame u ∘ dlsAngle,?_,?_⟩
  · let : IsFiniteMeasure (volume.restrict 𝔻) :=
      isFiniteMeasure_restrict.mpr (measure_ball_lt_top.ne)
    refine ⟨(memLp_const (dlsLoopMean h)).add hr.1,hr.2.1,hasWeakFDerivOn_iff.mpr ?_⟩
    intro v
    exact ((hasWeakLineDerivOn_const (dlsLoopMean h)).add
      (hr.2.2.hasWeakLineDerivOn v)).congr_ae_deriv (Eventually.of_forall fun _ => zero_add _)
  · simp only [Function.comp_apply]
    rw [dlsRadial_energy (dls_loop_memLp hu) hd',he]
    have hle : (∫ t in 𝓘, ‖u t‖^2) ≤ ∫ t in 𝓘, ‖deriv h t‖^2 := dls_loop_wirtinger hh hp hd
    linarith


/-- A competitor satisfying the estimate of (3.27) for every Euclidean
Sobolev loop, with both exact angular values and a weak trace. -/
theorem dls_planar_filling [NeZero n] (hh : AbsolutelyContinuousOnInterval h 0 𝓛)
    (hp : h 𝓛 = h 0) (hd : MemLp (deriv h) 2 (volume.restrict 𝓘)) :
    ∃ (ζ : Source 2 → Source n) (G : Fin 2 → Source 2 → Source n),
      DLSVectorGradient Ω 2 ζ G ∧
      HasSobolevTrace Ω (fun x => Sym.replicate 1 (ζ x)) (fun x => Sym.replicate 1 (ζ x)) ∧
      (∀ t ∈ 𝓘, ζ (dlsUnitCircle t) = h t) ∧
      (∫ x in 𝔹, ∑ j, ‖G j x‖^2) ≤ ∫ t in 𝓘, ‖deriv h t‖^2 := by
  obtain ⟨A,hA,hE⟩ := dlsLoopFill_gradient hh hp hd
  obtain ⟨G,hG,he⟩ := hA.to_vector
  refine ⟨dlsLoopFill h ∘ dlsPlane.symm,G,hG,?_,?_,he.trans_le hE⟩
  · let f := fun x => Sym.replicate 1 (dlsLoopFill h (dlsPlane.symm x))
    have hf : MemMetricSobolev 𝔹 2 f := by
      simpa only [f,Function.comp_def,rollDisk_one] using
        (dls_lemma_3_12_interior (Q:=1) (by decide) hA).1
    rw [← hasSobolevTraceAt_two]
    apply (hasSobolevTraceAt_iff_density (n := 1) (IsDLSLipschitzDomain.ball _ _) isBounded_ball hf).mpr
    filter_upwards [ae_slit_neg] with x hx
    have hc := (dlsLoopFill_continuousAt hh hx).comp (x := x) dlsPlane.symm.continuous.continuousAt
    have hi : Isometry (fun v : Source n => Sym.replicate 1 v) :=
      Isometry.of_dist_eq fun a b => matchingDist_one_replicate a b
    exact (hi.continuous.continuousAt.comp hc).tendsto.mono_left (dlsInteriorDensity_le_nhds Ω x)
  · intro t ht
    rw [Function.comp_apply,dlsUnitCircle,dlsPlane.symm_apply_apply]
    exact dlsLoopFill_boundary hp ht

end LeanGeometry.QValued
