module

public import LeanGeometry.Geometry.Kahler.GradientTrajectory
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Order.IntermediateValue

/-! # Open maximal gradient trajectories and finite endpoint continuation

The local Picard–Lindelöf flow is continuous in the initial point, so
points near a possible limit have a common existence time in one chart.
Uniqueness on intersections then glues the local trajectories and rules
out an endpoint at which the trajectory admits a limit.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter Set Metric
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Existence time can be chosen uniformly for all initial points in
some neighbourhood and for all initial times. -/
theorem exists_gradient_curve_near (hw : IsPositiveForm w) (f : FunR) (x : X) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ y in 𝓝 x, ∀ s : ℝ, ∃ γ : ℝ → X,
      γ s = y ∧ hw.IsGradientCurveOn f γ (ball s ε) := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hA := (hw.chartGradient_smooth f e hz).of_le (m := 1) (by simp)
  obtain ⟨δ, hδ, a, r, L, K, hr, hp⟩ := IsPicardLindelof.of_contDiffAt_one hA
  obtain ⟨F, hF, hc⟩ := (hp 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have h₀ : (0 : ℝ) ∈ Ioo (0 - δ) (0 + δ) := ⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩
  have hr' : 0 < (r : ℝ) := hr
  have hB := closedBall_mem_nhds (e.val x) hr'
  have hcont : ContinuousAt F (e.val x, 0) :=
    hc.continuousAt (prod_mem_nhds hB (Icc_mem_nhds h₀.1 h₀.2))
  have hFt : F (e.val x, 0) ∈ e.val.target := by
    rw [(hF _ (mem_closedBall_self hr'.le)).1]
    exact hz
  obtain ⟨U, hU, J, hJ, hsub⟩ := mem_nhds_prod_iff.mp
    (hcont.preimage_mem_nhds (e.val.open_target.mem_nhds hFt))
  obtain ⟨ε, hε, hsmall⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hJ (isOpen_Ioo.mem_nhds h₀))
  refine ⟨ε, hε, ?_⟩
  filter_upwards [e.val.open_source.mem_nhds hx,
    (e.val.continuousAt hx).preimage_mem_nhds (inter_mem hU hB)] with y hy hY
  obtain ⟨h₁, h₂⟩ := hF (e.val y) hY.2
  intro s
  let β (t : ℝ) := F (e.val y, t - s)
  let γ := e.val.symm ∘ β
  refine ⟨γ, ?_, ?_⟩
  · simp only [γ, Function.comp_apply, β, sub_self, h₁, e.val.left_inv hy]
  intro t ht
  have hnear : t - s ∈ J ∩ Ioo (0 - δ) (0 + δ) :=
    hsmall (by simpa only [mem_ball, Real.dist_eq, sub_zero] using ht)
  have htarg : β t ∈ e.val.target := hsub (show (e.val y, t - s) ∈ U ×ˢ J from ⟨hY.1, hnear.1⟩)
  have hd : HasDerivAt β (hw.chartGradient f e (β t)) t :=
    ((h₂ _ (Ioo_subset_Icc_self hnear.2)).hasDerivAt
      (Icc_mem_nhds hnear.2.1 hnear.2.2)).comp_sub_const t s
  have hγ : ContinuousAt γ t := (e.val.continuousAt_symm htarg).comp hd.continuousAt
  refine ⟨hγ, fun q hq ↦ hw.hasDerivAt_gradient_change f γ e q (e.val.map_target htarg) hq hγ ?_⟩
  have heq : e.val ∘ γ =ᶠ[𝓝 t] β :=
    (hd.continuousAt.eventually (e.val.open_target.eventually_mem htarg)).mono
      fun _ hu ↦ e.val.right_inv hu
  rw [show e.val (γ t) = β t from heq.eq_of_nhds]
  exact hd.congr_of_eventuallyEq heq


variable {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {γ η : ℝ → X} {I J : Set ℝ}

private theorem congr_curve (hγ : hw.IsGradientCurveOn f γ I) (hI : IsOpen I)
    (he : EqOn η γ I) : hw.IsGradientCurveOn f η I := by
  intro t ht
  have h : η =ᶠ[𝓝 t] γ := (hI.eventually_mem ht).mono fun _ hu ↦ he hu
  obtain ⟨hc, hd⟩ := hγ t ht
  refine ⟨hc.congr h.symm, fun e hx ↦ ?_⟩
  rw [he ht] at hx ⊢
  exact (hd e hx).congr_of_eventuallyEq (h.fun_comp e.val)

variable [T2Space X]

private theorem curve_overlap (hγ : hw.IsGradientCurveOn f γ I) (hη : hw.IsGradientCurveOn f η J)
    (hI : IsOpen I) (hJ : IsOpen J) (cI : OrdConnected I) (cJ : OrdConnected J)
    {s : ℝ} (hs : s ∈ I ∩ J) (he : γ s = η s) : EqOn γ η (I ∩ J) :=
  (hγ.mono inter_subset_left).eqOn (hη.mono inter_subset_right)
    (hI.inter hJ) (cI.inter cJ).isPreconnected hs he

private theorem ball_ordConnected (x ε : ℝ) : OrdConnected (ball x ε) := by
  rw [Real.ball_eq_Ioo]
  infer_instance

/-- The union of all open solution intervals through the initial point
is itself an open solution interval. -/
theorem exists_maximal_gradient_curve (hw : IsPositiveForm w) (f : FunR) (x : X) :
    ∃ (I : Set ℝ) (γ : ℝ → X), IsOpen I ∧ OrdConnected I ∧ 0 ∈ I ∧ γ 0 = x ∧
      hw.IsGradientCurveOn f γ I ∧ ∀ (J : Set ℝ) (η : ℝ → X),
        IsOpen J → OrdConnected J → 0 ∈ J → η 0 = x → hw.IsGradientCurveOn f η J →
          J ⊆ I ∧ EqOn γ η J := by
  classical
  let C := {I : Set ℝ | IsOpen I ∧ OrdConnected I ∧ 0 ∈ I ∧
    ∃ γ : ℝ → X, γ 0 = x ∧ hw.IsGradientCurveOn f γ I}
  let U := ⋃₀ C
  have hu : IsOpen U := isOpen_sUnion fun _ h ↦ h.1
  have hconn : OrdConnected U := (isPreconnected_sUnion 0 C (fun _ h ↦ h.2.2.1)
    (fun _ h ↦ h.2.1.isPreconnected)).ordConnected
  have hc (t : ℝ) (ht : t ∈ U) : ∃ γ : ℝ → X, γ 0 = x ∧
      ∃ I ∈ C, t ∈ I ∧ hw.IsGradientCurveOn f γ I := by
    obtain ⟨I, hI, htI⟩ := ht
    obtain ⟨γ, h₀, hγ⟩ := hI.2.2.2
    exact ⟨γ, h₀, I, hI, htI, hγ⟩
  let γ (t : ℝ) := if ht : t ∈ U then (hc t ht).choose t else x
  have heq {I} (hI : I ∈ C) {η : ℝ → X} (hη : hw.IsGradientCurveOn f η I)
      (h₀ : η 0 = x) : EqOn γ η I := by
    intro t ht
    have htU : t ∈ U := subset_sUnion_of_mem hI ht
    unfold γ
    rw [dite_eq_left htU]
    obtain ⟨hp, J, hJ, htJ, hd⟩ := (hc t htU).choose_spec
    exact curve_overlap hd hη hJ.1 hI.1 hJ.2.1 hI.2.1 ⟨hJ.2.2.1, hI.2.2.1⟩
      (hp.trans h₀.symm) ⟨htJ, ht⟩
  obtain ⟨ε, hε, hnear⟩ := hw.exists_gradient_curve_near f x
  obtain ⟨η, hη₀, hη⟩ := hnear.self_of_nhds 0
  have h₀ : (0 : ℝ) ∈ U := ⟨ball 0 ε, ⟨isOpen_ball, ball_ordConnected _ _,
    mem_ball_self hε, η, hη₀, hη⟩, mem_ball_self hε⟩
  refine ⟨U, γ, hu, hconn, h₀, ?_, ?_, ?_⟩
  · unfold γ
    rw [dite_eq_left h₀]
    exact (hc 0 h₀).choose_spec.1
  · rintro t ⟨I, hI, ht⟩
    obtain ⟨p, hp₀, hp⟩ := hI.2.2.2
    exact congr_curve hp hI.1 (heq hI hp hp₀) t ht
  · intro J p hJ cJ hz hp₀ hp
    have h : J ∈ C := ⟨hJ, cJ, hz, p, hp₀, hp⟩
    exact ⟨subset_sUnion_of_mem h, heq h hp hp₀⟩


/-- If a finite boundary point admits a limit in the manifold, extend
the trajectory across it. The new local solution starts at a nearby
interior time and agrees with the old one on the entire overlap. -/
theorem IsGradientCurveOn.extend_of_tendsto (hγ : hw.IsGradientCurveOn f γ I)
    (hI : IsOpen I) (hc : OrdConnected I) {t : ℝ} (ht : t ∈ closure I)
    {x : X} (hl : Tendsto γ (𝓝[I] t) (𝓝 x)) :
    ∃ (J : Set ℝ) (η : ℝ → X), IsOpen J ∧ OrdConnected J ∧ I ⊆ J ∧ t ∈ J ∧
      EqOn η γ I ∧ hw.IsGradientCurveOn f η J := by
  classical
  obtain ⟨ε, hε, hnear⟩ := hw.exists_gradient_curve_near f x
  have : (𝓝[I] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht
  have hn : ∀ᶠ u in 𝓝[I] t, u ∈ I ∧ u ∈ ball t ε :=
    eventually_mem_set.mpr (inter_mem_nhdsWithin I (ball_mem_nhds t hε))
  obtain ⟨s, ⟨hs, hst⟩, h⟩ := (hn.and (hl.eventually hnear)).exists
  obtain ⟨η, hη₀, hη⟩ := h s
  let B := ball s ε
  have hB : IsOpen B := isOpen_ball
  have cB : OrdConnected B := ball_ordConnected _ _
  have hsB : s ∈ B := mem_ball_self hε
  have he : EqOn γ η (I ∩ B) := curve_overlap hγ hη hI hB hc cB ⟨hs, hsB⟩ hη₀.symm
  let p := I.piecewise γ η
  have hp : EqOn p γ I := piecewise_eqOn I γ η
  have hp' : EqOn p η B := by
    intro u hu
    by_cases hIu : u ∈ I
    · exact (hp hIu).trans (he ⟨hIu, hu⟩)
    · exact piecewise_eq_of_notMem _ _ _ hIu
  have hconn := IsPreconnected.union s hs hsB hc.isPreconnected cB.isPreconnected
  refine ⟨I ∪ B, p, hI.union hB, hconn.ordConnected, subset_union_left,
    Or.inr (mem_ball_comm.mp hst), hp, ?_⟩
  rintro u (hu | hu)
  · exact congr_curve hγ hI hp u hu
  · exact congr_curve hη hB hp' u hu

/-- Existence of limits at finite endpoints suffices for global existence
of the gradient trajectory through every initial point. -/
theorem exists_global_gradient_curve_of_tendsto (hw : IsPositiveForm w) (f : FunR) (x : X)
    (hlimit : ∀ {U : Set ℝ} {γ : ℝ → X}, IsOpen U → OrdConnected U → 0 ∈ U →
      hw.IsGradientCurveOn f γ U → ∀ t ∈ closure U, ∃ y : X, Tendsto γ (𝓝[U] t) (𝓝 y)) :
    ∃ γ : ℝ → X, γ 0 = x ∧ hw.IsGradientCurveOn f γ univ := by
  obtain ⟨I, γ, hI, hc, hz, h₀, hγ, hmax⟩ := hw.exists_maximal_gradient_curve f x
  have hclosed : IsClosed I := by
    apply isClosed_of_closure_subset
    intro t ht
    obtain ⟨y, hy⟩ := hlimit hI hc hz hγ t ht
    obtain ⟨J, η, hJ, cJ, hsub, htJ, he, hη⟩ := hγ.extend_of_tendsto hI hc ht hy
    exact (hmax J η hJ cJ (hsub hz) ((he hz).trans h₀) hη).1 htJ
  rw [IsClopen.eq_univ ⟨hclosed, hI⟩ ⟨0, hz⟩] at hγ
  exact ⟨γ, h₀, hγ⟩

end LeanGeometry.Kahler.IsPositiveForm
