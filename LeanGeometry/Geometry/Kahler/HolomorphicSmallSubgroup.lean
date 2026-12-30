module

public import LeanGeometry.Topology.IsometricFlowClosure
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.Complex.Basic
import LeanGeometry.Geometry.Complex.HolomorphicChartLimit
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Small subgroups of holomorphic transformations

A uniformly small holomorphic displacement on a ball grows under squaring
on a smaller ball, by the Schwarz lemma. A subgroup with such a uniform
bound therefore acts trivially there. Analytic continuation gives the
global conclusion on a connected manifold. This applies to the entire
isometric closure of a holomorphic flow by holomorphic convergence in charts.
-/

public section
namespace LeanGeometry

namespace Kahler

open Set Filter Metric IsManifold
open scoped ContDiff Manifold Topology

private theorem eventually_small_displacement {E X : Type*} [PseudoMetricSpace E]
    [TopologicalSpace X] (G : Type*) [Group G] [TopologicalSpace G] [MulAction G X]
    [ContinuousSMul G X] (e : OpenPartialHomeomorph X E)
    {K : Set E} (hc : IsCompact K) (hk : K ⊆ e.target) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in 𝓝 (1 : G), ∀ y ∈ K,
      g • e.symm y ∈ e.source ∧ dist (e (g • e.symm y)) y < ε := by
  apply hc.eventually_forall_of_forall_eventually
  intro y hy
  let F : G × E → X := fun a ↦ a.1 • e.symm a.2
  have hF : ContinuousAt F (1, y) :=
    continuousAt_fst.smul ((e.continuousAt_symm (hk hy)).comp continuousAt_snd)
  have hm : F (1, y) ∈ e.source := by
    simpa only [F, one_smul] using e.map_target (hk hy)
  have hdist : ContinuousAt (fun a : G × E ↦ dist (e (F a)) a.2) (1, y) :=
    ((e.continuousAt hm).comp hF).dist continuousAt_snd
  exact (hF.eventually (e.open_source.eventually_mem hm)).and
    (hdist.eventually_lt continuousAt_const (by
      simpa only [F, one_smul, e.right_inv (hk hy), dist_self] using hε))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- If the displacement is smaller than a quarter of the radius, the displacement
at the center grows by at least a factor of three halves under squaring. -/
private theorem dist_le_two_thirds_dist_sq {z : E} {r : ℝ} (hr : 0 < r) {f : E → E}
    (hd : DifferentiableOn ℂ f (ball z r))
    (hb : ∀ y ∈ ball z r, dist (f y) y < r / 4) :
    dist (f z) z ≤ 2 / 3 * dist (f (f z)) z := by
  let d := fun y ↦ f y - y
  have h₀ := hb z (mem_ball_self hr)
  have hm : MapsTo d (ball z r) (closedBall (d z) (r / 2)) := by
    intro y hy
    apply mem_closedBall.mpr
    have h := dist_triangle_right (d y) (d z) 0
    simp only [dist_zero_right, d, ← dist_eq_norm_sub] at h
    linarith only [h, hb y hy, h₀]
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := d)
    (hd.sub differentiableOn_id) hm (z := f z) (mem_ball.mpr (by linarith only [h₀, hr]))
  rw [show r / 2 / r = 1 / 2 by field_simp] at hs
  have ht : 2 * dist (f z) z ≤ dist (f (f z)) z + dist (d (f z)) (d z) := by
    simp only [dist_eq_norm_sub]
    rw [← Complex.norm_two, ← norm_smul,
      show (2 : ℂ) • (f z - z) = (f (f z) - z) - (d (f z) - d z) by
        rw [two_smul]
        dsimp [d]
        abel]
    exact norm_sub_le _ _
  linarith only [ht, hs]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ, E) ω X]

local notation "I" => 𝓘(ℂ, E)

private theorem holomorphic_in_chart {f : X → X} (hf : ContMDiff I I ω f)
    {x y : X} {z : E} (hz : z ∈ (chartAt E x).target)
    (hy : f ((chartAt E x).symm z) ∈ (chartAt E y).source) :
    ContDiffAt ℂ ω (chartAt E y ∘ f ∘ (chartAt E x).symm) z :=
  contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas y) hy).comp z
      ((hf _).comp z (contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hz)))

private theorem eq_id_of_holomorphic [T2Space X] [PreconnectedSpace X] {f : X → X}
    (hf : ContMDiff I I ω f) {x₀ : X} (he : f =ᶠ[𝓝 x₀] id) : f = id := by
  let s := {x | f =ᶠ[𝓝 x] id}
  suffices h : IsClopen s by
    funext x
    have hx : x ∈ s := by
      rw [h.eq_univ ⟨x₀, he⟩]
      exact mem_univ _
    exact hx.self_of_nhds
  refine ⟨isClosed_of_closure_subset ?_, isOpen_setOfPred_eventually_nhds⟩
  intro x hx
  have hfx : f x = x :=
    closure_minimal (s := s) (fun _ hz ↦ hz.self_of_nhds)
      (isClosed_eq hf.continuous continuous_id) hx
  let e := chartAt E x
  have hx' : x ∈ e.source := mem_chart_source _ _
  have hU : e.target ∩ (f ∘ e.symm) ⁻¹' e.source ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds (e.map_source hx')) <|
      (hf.continuous.continuousAt.tendsto.comp (e.tendsto_symm hx'))
        (e.open_source.mem_nhds (show f x ∈ e.source by rwa [hfx]))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  have hball : e.source ∩ e ⁻¹' ball (e x) r ∈ 𝓝 x :=
    inter_mem (e.open_source.mem_nhds hx')
      ((e.continuousAt hx').preimage_mem_nhds (ball_mem_nhds _ hr))
  obtain ⟨y, ⟨hy, hy'⟩, hys⟩ := mem_closure_iff_nhds.mp hx _ hball
  have hc : AnalyticOnNhd ℂ (e ∘ f ∘ e.symm) (ball (e x) r) :=
    fun _ hz ↦ (holomorphic_in_chart hf (hsub hz).1 (hsub hz).2).analyticAt
  have hg : e ∘ f ∘ e.symm =ᶠ[𝓝 (e y)] id := by
    filter_upwards [(e.tendsto_symm hy).eventually hys,
      e.open_target.mem_nhds (e.map_source hy)] with z hz hz'
    simp only [Function.comp_apply, hz, id_eq, e.right_inv hz']
  have heq := hc.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
    (convex_ball _ _).isPreconnected hy' hg
  filter_upwards [hball] with w hw
  have hm : f (e.symm (e w)) ∈ e.source := (hsub hw.2).2
  have hw' : e (f (e.symm (e w))) = e w := heq hw.2
  rw [e.left_inv hw.1] at hm hw'
  exact e.injOn hm hw.1 hw'

variable {G : Type*} [Group G] [TopologicalSpace G] [MulAction G X] [ContinuousSMul G X]

/-- A faithful continuous action on a connected finite-dimensional complex manifold by
holomorphic transformations admits an identity neighborhood containing no nontrivial
subgroup. No Lie or compactness assumption on the acting group is needed. -/
theorem no_small_subgroups_of_holomorphic [FiniteDimensional ℂ E] [T2Space X]
    [ConnectedSpace X] [FaithfulSMul G X]
    (hh : ∀ g : G, ContMDiff I I ω (fun x : X ↦ g • x)) :
    ∃ U ∈ 𝓝 (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥ := by
  let := FiniteDimensional.proper ℂ E
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source _ _
  obtain ⟨R, hR, hK⟩ := nhds_basis_closedBall.mem_iff.mp
    (e.open_target.mem_nhds (e.map_source hx))
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hU := eventually_small_displacement G e (isCompact_closedBall _ _) hK
    (show 0 < r / 4 by positivity)
  refine ⟨_, hU, fun H hH ↦ H.eq_bot_iff_forall.mpr ?_⟩
  intro a ha
  apply eq_of_smul_eq_smul (α := X)
  suffices h : (fun y : X ↦ a • y) = id by
    intro y
    exact (congrFun h y).trans (one_smul G y).symm
  apply eq_id_of_holomorphic (hh a) (x₀ := x)
  filter_upwards [e.open_source.mem_nhds hx,
    (e.continuousAt hx).preimage_mem_nhds (ball_mem_nhds _ hr)] with y hy hy'
  let z := e y
  have hz : dist z (e x) < r := hy'
  have hR' : r + dist z (e x) ≤ R := (add_le_add le_rfl hz.le).trans_eq (add_halves R)
  have hsub : ball z r ⊆ closedBall (e x) R :=
    (ball_subset_ball' hR').trans ball_subset_closedBall
  let F (g : H) := e ∘ (fun u : X ↦ (g : G) • u) ∘ e.symm
  let d (g : H) := dist (F g z) z
  have hm (g : H) (u) (hu : u ∈ ball z r) :
      (g : G) • e.symm u ∈ e.source ∧ dist (F g u) u < r / 4 :=
    hH g.property u (hsub hu)
  have hbd : BddAbove (range d) := by
    refine ⟨r / 4, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact (hm g z (mem_ball_self hr)).2.le
  -- The supremum over the subgroup need not be attained.
  have hsup : (⨆ g, d g) ≤ 2 / 3 * ⨆ g, d g := by
    apply ciSup_le
    intro g
    have hd : DifferentiableOn ℂ (F g) (ball z r) := fun u hu ↦
      ((holomorphic_in_chart (hh g) (hK (hsub hu))
        (hm g u hu).1).differentiableAt (by simp)).differentiableWithinAt
    have hsq : F g (F g z) = F (g * g) z := by
      simp only [F, Function.comp_apply, e.left_inv (hm g z (mem_ball_self hr)).1,
        Subgroup.coe_mul, mul_smul]
    have h := dist_le_two_thirds_dist_sq hr hd (fun u hu ↦ (hm g u hu).2)
    rw [hsq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_ciSup hbd (g * g)) (by norm_num))
  have ha' : a • e.symm z ∈ e.source := (hm ⟨a, ha⟩ z (mem_ball_self hr)).1
  have hd : dist (e (a • e.symm z)) z ≤ 0 :=
    (le_ciSup hbd ⟨a, ha⟩).trans (by linarith only [hsup])
  dsimp [z] at ha' hd
  rw [e.left_inv hy] at ha' hd
  exact e.injOn ha' hy (dist_le_zero.mp hd)

end Kahler

namespace isometricFlowClosure

open Set Filter Kahler
open scoped ContDiff Manifold Topology

variable {n : ℕ} {T X : Type*} [TopologicalSpace T] [AddGroup T] [EMetricSpace X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V" => (Fin n → ℂ)
local notation "I" => 𝓘(ℂ, V)

variable (Φ : Flow T X) (hi : ∀ t, Isometry (Φ t))

/-- All elements of the isometric closure of a holomorphic flow act holomorphically. -/
theorem contMDiff_smul (hh : ∀ t, ContMDiff I I ω (Φ t))
    (g : isometricFlowClosure Φ hi) :
    ContMDiff I I ω (fun x : X ↦ g • x) := by
  let l := 𝓝[range (time Φ hi)] g
  have : l.NeBot := (denseRange_time Φ hi).nhdsWithin_neBot g
  let F : isometricFlowClosure Φ hi → X → X := fun k x ↦ k • x
  have hc : Continuous (F g) := continuous_const_smul g
  have ht (x : X) : Tendsto (fun p : isometricFlowClosure Φ hi × X ↦ F p.1 p.2)
      (l ×ˢ 𝓝 x) (𝓝 (F g x)) :=
    (tendsto_fst.mono_right nhdsWithin_le_nhds).smul tendsto_snd
  intro x
  let e := achart V x
  let q := achart V (F g x)
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hq : F g (e.val.symm (e.val x)) ∈ q.val.source := by
    rw [e.val.left_inv hx]
    exact mem_chart_source _ _
  have hd : ∀ᶠ i in l, ∀ y ∈ e.val.target, F i (e.val.symm y) ∈ q.val.source →
      DifferentiableAt ℂ (q.val ∘ F i ∘ e.val.symm) y := by
    filter_upwards [self_mem_nhdsWithin] with i hi'
    obtain ⟨t, rfl⟩ := hi'
    intro y hy hy'
    exact (holomorphic_in_chart (hh t.toAdd) (x := x) (y := F g x) hy hy').differentiableAt
      (by simp)
  exact contMDiffAt_iff.mpr ⟨hc.continuousAt,
    (holomorphic_chart_limit hc ht e q hd (e.val.map_source hx) hq).1.contDiffWithinAt⟩

/-- The closure of the time maps of a holomorphic isometric flow on a connected complex
manifold has no small subgroups. -/
theorem no_small_subgroups [ConnectedSpace X] (hh : ∀ t, ContMDiff I I ω (Φ t)) :
    ∃ U ∈ 𝓝 (1 : isometricFlowClosure Φ hi),
      ∀ H : Subgroup (isometricFlowClosure Φ hi), (H : Set _) ⊆ U → H = ⊥ :=
  no_small_subgroups_of_holomorphic (contMDiff_smul (n := n) Φ hi hh)

end isometricFlowClosure
end LeanGeometry
