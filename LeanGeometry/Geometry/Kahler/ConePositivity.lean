module

public import LeanGeometry.Geometry.Kahler.ConeGradient
public import Mathlib.Dynamics.Flow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

/-! # Bounds for the normalized potential along gradient orbits

In Xu–Zhang §4, contraction to the vertex gives eventual two-sided bounds
for the Kähler potential on each backward orbit. Its derivative along the
orbit is twice the normalized soliton potential. Comparing this derivative
with secant slopes forces a zero backward limit. The zero set in the regular
locus consists precisely of the stationary orbits.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter Set
open scoped Manifold ContDiff Topology

private theorem slope_bounds {f p : ℝ → ℝ} (hm : Monotone f)
    (hd : ∀ t, HasDerivAt p (2 * f t) t) {L C : ℝ}
    (hb : ∀ᶠ t in atBot, p t ∈ Icc L C) :
    (∀ s, 0 ≤ f s) ∧ L ≤ p 0 ∧ Tendsto f atBot (𝓝 0) := by
  let S (s t : ℝ) := (p s - p t) / (s - t)
  have hs (s : ℝ) : ∀ᶠ t in atBot, 2 * f t ≤ S s t ∧ S s t ≤ 2 * f s := by
    filter_upwards [eventually_lt_atBot s] with t ht
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope p (fun u ↦ 2 * f u) ht
      (fun u _ ↦ (hd u).continuousAt.continuousWithinAt) (fun u _ ↦ hd u)
    unfold S
    rw [← he]
    exact ⟨by linarith only [hm hc.1.le], by linarith only [hm hc.2.le]⟩
  have hS (s : ℝ) : Tendsto (S s) atBot (𝓝 0) := by
    have ht : Tendsto (fun t ↦ s - t) atBot atTop := by
      simpa only [sub_eq_add_neg] using
        (tendsto_const_nhds (x := s)).add_atTop tendsto_neg_atBot_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (ht.const_div_atTop (p s - C)) (ht.const_div_atTop (p s - L)) ?_ ?_
    · filter_upwards [hb, eventually_lt_atBot s] with t h ht'
      exact div_le_div_of_nonneg_right (sub_le_sub_left h.2 _) (sub_nonneg.mpr ht'.le)
    · filter_upwards [hb, eventually_lt_atBot s] with t h ht'
      exact div_le_div_of_nonneg_right (sub_le_sub_left h.1 _) (sub_nonneg.mpr ht'.le)
  have hnn (s : ℝ) : 0 ≤ f s := by
    have hh : ∀ᶠ t in atBot, S s t ≤ 2 * f s := (hs s).mono fun _ h ↦ h.2
    linarith only [le_of_tendsto (hS s) hh]
  have hp := monotone_of_hasDerivAt_nonneg hd (fun t ↦ mul_nonneg (by norm_num) (hnn t))
  obtain ⟨t, hb', ht⟩ := (hb.and (eventually_le_atBot 0)).exists
  refine ⟨hnn, hb'.1.trans (hp ht), ?_⟩
  have htop : Tendsto (fun t ↦ S 0 t / 2) atBot (𝓝 0) := by simpa using (hS 0).div_const 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (Eventually.of_forall hnn) ?_
  filter_upwards [hs 0] with t h
  linarith only [h.1]

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Differentiating a smooth real function along a gradient flow recovers
its chartwise directional derivative at each point of the orbit. -/
theorem hasDerivAt_gradient_flow (hw : IsPositiveForm w) {f : FunR} (Φ : Flow ℝ X)
    (hflow : ∀ x t (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Φ s x)) (hw.chartGradient f e (e.val (Φ t x))) t)
    (p : FunR) (g : X → ℝ)
    (h : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℝ (p ∘ e.val.symm) z (hw.chartGradient f e z) = g (e.val.symm z))
    (x : X) (t : ℝ) :
    HasDerivAt (fun s ↦ p (Φ s x)) (g (Φ t x)) t := by
  let e : Chart n X := achart V (Φ t x)
  have hx : Φ t x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hh := ((smooth_in_chart p e hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    t (hflow x t e hx)
  rw [h e _ hz, e.val.left_inv hx] at hh
  apply hh.congr_of_eventuallyEq
  have hc : Continuous (fun s ↦ Φ s x) := Φ.continuous continuous_id continuous_const
  filter_upwards [hc.continuousAt.eventually (e.val.open_source.eventually_mem hx)] with s hs
  exact congrArg p (e.val.left_inv hs).symm

private theorem stationary_of_zero (hw : IsPositiveForm w) {f : FunR} (Φ : Flow ℝ X)
    (hflow : ∀ x t (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Φ s x)) (hw.chartGradient f e (e.val (Φ t x))) t)
    (x : X) (hd : ∀ t, HasDerivAt (fun s ↦ f (Φ s x)) (hw.gradientSq f (Φ t x)) t)
    (hz : ∀ t, t < 0 → f (Φ t x) = 0) : ∀ t, Φ t x = x := by
  let e := achart V (Φ (-1) x)
  have hx : Φ (-1) x ∈ e.val.source := mem_chart_source _ _
  have hc : Continuous (fun s ↦ Φ s x) := Φ.continuous continuous_id continuous_const
  have hn : ∀ᶠ t in 𝓝 (-1 : ℝ), t < 0 ∧ Φ t x ∈ e.val.source :=
    (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0)).and
      (hc.continuousAt.eventually (e.val.open_source.eventually_mem hx))
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp hn
  have hd' (t : ℝ) (ht : t ∈ Metric.ball (-1) r) :
      HasDerivAt (fun s ↦ e.val (Φ s x)) 0 t := by
    obtain ⟨ht0, hte⟩ := hb t ht
    have heq : (fun s ↦ f (Φ s x)) =ᶠ[𝓝 t] fun _ ↦ 0 := (gt_mem_nhds ht0).mono hz
    have h0 := (hd t).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq heq)
    have hgrad : hw.chartGradient f e (e.val (Φ t x)) = 0 := by
      by_contra hne
      have hh := hw.gradientSq_apply f e (e.val.map_source hte)
      rw [e.val.left_inv hte, h0] at hh
      exact (hw e _ (e.val.map_source hte) _ hne).ne hh
    exact hgrad ▸ hflow x t e hte
  have hl : IsLocallyConstant (fun t ↦ Φ t x) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro s
    have ht : Tendsto (fun t ↦ (t - s) - 1) (𝓝 s) (𝓝 (-1)) := by
      simpa using ((tendsto_id (α := ℝ) (x := 𝓝 s)).sub_const s).sub_const 1
    filter_upwards [ht.eventually (Metric.ball_mem_nhds _ hr)] with t h
    have hh : e.val (Φ ((t - s) - 1) x) = e.val (Φ (-1) x) :=
      Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
        (fun u hu ↦ (hd' u hu).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ (hd' u hu).deriv) h (Metric.mem_ball_self hr)
    have he := congrArg (Φ (s + 1)) (e.val.injOn (hb _ h).2 hx hh)
    rw [← Φ.map_add, ← Φ.map_add, show s + 1 + (t - s - 1) = t by ring,
      show s + 1 + -1 = s by ring] at he
    exact he
  intro t
  exact (hl.apply_eq_of_preconnectedSpace t 0).trans (Φ.map_zero_apply _)

/-- An eventual bound near the attracting vertex gives global lower bounds
on the regular locus and identifies the precise domain of positive radius. -/
theorem bounds_of_backward_orbits (hw : IsPositiveForm w) {f φ : FunR} (Φ : Flow ℝ X)
    (hflow : ∀ x t (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Φ s x)) (hw.chartGradient f e (e.val (Φ t x))) t)
    (hpair : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℝ (φ ∘ e.val.symm) z (hw.chartGradient f e z) = 2 * f (e.val.symm z))
    {L C : ℝ} (hb : ∀ x, ∀ᶠ t in atBot, φ (Φ t x) ∈ Icc L C) (x : X) :
    0 ≤ f x ∧ L ≤ φ x ∧ Tendsto (fun t ↦ f (Φ t x)) atBot (𝓝 0) ∧
      (f x = 0 ↔ ∀ t, Φ t x = x) := by
  have hd := hw.hasDerivAt_gradient_flow Φ hflow f (hw.gradientSq f) (fun e z hz ↦ by
    rw [← hw.chartGradient_pairing f e hz, hw.gradientSq_apply f e hz]) x
  have hm := monotone_of_hasDerivAt_nonneg hd (fun t ↦ hw.gradientSq_nonneg f _)
  obtain ⟨hn, hl, ht⟩ := slope_bounds hm
    (hw.hasDerivAt_gradient_flow Φ hflow φ (fun y ↦ 2 * f y) hpair x) (hb x)
  have h0 := hn 0
  rw [Φ.map_zero_apply] at h0 hl
  refine ⟨h0, hl, ht, ?_⟩
  constructor
  · intro hx
    apply hw.stationary_of_zero Φ hflow x hd
    intro t htt
    have he : f (Φ t x) ≤ f (Φ 0 x) := hm htt.le
    rw [Φ.map_zero_apply, hx] at he
    exact le_antisymm he (hn t)
  · intro he
    simp only [he] at ht
    exact tendsto_nhds_unique tendsto_const_nhds ht

end LeanGeometry.Kahler.IsPositiveForm
