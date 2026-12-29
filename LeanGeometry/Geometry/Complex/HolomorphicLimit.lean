module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Holomorphic limits in finite-dimensional complex charts

Restrict to complex coordinate lines and apply Osgood's lemma to obtain analyticity of the
limit. The Schwarz estimate on smaller balls gives locally uniform convergence in operator
norm. The chart application starts with joint convergence in the parameter and base point.
-/

public section

namespace LeanGeometry.Kahler

open Filter Set Metric
open scoped ContDiff Topology

variable {ι : Type*} {l : Filter ι} [l.NeBot]

private theorem locallyUniform_of_tendsto_prod {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {F : ι → X → Y} {f : X → Y} {U : Set X}
    (hlim : ∀ x ∈ U, Tendsto (fun p : ι × X ↦ F p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (f x))) :
    TendstoLocallyUniformlyOn F f l U := by
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε x hx
  obtain ⟨A, hA, B, hB, h⟩ :=
    tendsto_prod_iff.mp (hlim x hx) _ (ball_mem_nhds _ (half_pos hε))
  refine ⟨B ∩ U, inter_mem (mem_nhdsWithin_of_mem_nhds hB) self_mem_nhdsWithin, ?_⟩
  filter_upwards [hA] with i hi y hy
  have hy' : Tendsto (fun j ↦ F j y) l (𝓝 (f y)) :=
    (hlim y hy.2).comp (tendsto_id.prodMk tendsto_const_nhds)
  have hdist : dist (f y) (f x) ≤ ε / 2 :=
    le_of_tendsto (hy'.dist tendsto_const_nhds) (eventually_of_mem hA fun j hj ↦
      (mem_ball.mp (h j y hj hy.1)).le)
  exact lt_of_le_of_lt (dist_triangle_right (f y) (F i y) (f x))
    ((add_lt_add_of_le_of_lt hdist (mem_ball.mp (h i y hi hy.1))).trans_eq (add_halves ε))

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  {F : ι → E → G} {f : E → G} {U : Set E}

private theorem analyticOnNhd_of_locallyUniform (hU : IsOpen U)
    (hlim : TendstoLocallyUniformlyOn F f l U)
    (hd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U) :
    AnalyticOnNhd ℂ f U := by
  have hc := hlim.continuousOn (hd.mono fun _ hi ↦ hi.continuousOn).frequently
  have hline (g : ℂ → E) (hg : Differentiable ℂ g) {z : ℂ} (hz : g z ∈ U) :
      DifferentiableAt ℂ (f ∘ g) z := by
    have hV := hU.preimage hg.continuous
    have hl := hlim.comp g (mapsTo_preimage g U) hg.continuous.continuousOn
    exact (hl.differentiableOn (hd.mono fun _ hi ↦
      hi.comp hg.differentiableOn (mapsTo_preimage g U)) hV).differentiableAt (hV.mem_nhds hz)
  let e := (Module.finBasis ℂ E).equivFunL
  have ha : AnalyticOnNhd ℂ (f ∘ e.symm) (e.symm ⁻¹' U) := by
    refine (hc.comp e.symm.continuous.continuousOn
      (mapsTo_preimage _ _)).analyticOnNhd_of_differentiableAt_update
        (hU.preimage e.symm.continuous) ?_
    intro y hy j
    refine hline (fun z ↦ e.symm (Function.update y j z)) ?_ ?_
    · exact e.symm.differentiable.comp fun z ↦ (hasDerivAt_update y j z).differentiableAt
    · rwa [Function.update_eq_self]
  intro x hx
  have hax := ha (e x) (by simpa only [mem_preimage, e.symm_apply_apply] using hx)
  simpa only [Function.comp_def, e.symm_apply_apply] using hax.comp (e.analyticAt x)

/-- A locally uniform limit of holomorphic maps on an open subset of a finite-dimensional
complex normed space is analytic. The complex Fréchet derivatives converge locally uniformly
in operator norm, even for Banach-valued maps. -/
theorem analyticOnNhd_and_tendstoLocallyUniformlyOn_fderiv (hU : IsOpen U)
    (hlim : TendstoLocallyUniformlyOn F f l U)
    (hd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U) :
    AnalyticOnNhd ℂ f U ∧ TendstoLocallyUniformlyOn (fun i ↦ fderiv ℂ (F i)) (fderiv ℂ f) l U := by
  have ha := analyticOnNhd_of_locallyUniform hU hlim hd
  refine ⟨ha, Metric.tendstoLocallyUniformlyOn_iff.mpr ?_⟩
  intro ε hε x hx
  let := FiniteDimensional.proper ℂ E
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have hr' := half_pos hr
  have hunif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall x r)).mp (hlim.mono hsub)
  let M := ε / 2 * (r / 2)
  have hM : 0 < M := mul_pos (half_pos hε) hr'
  refine ⟨closedBall x (r / 2), mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hr'), ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif _ (half_pos hM), hd] with i hi hi' y hy
  have hball : ball y (r / 2) ⊆ closedBall x r :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall'
      ((add_le_add le_rfl (mem_closedBall.mp hy)).trans_eq (add_halves r)))
  have hy' := hball (mem_ball_self hr')
  have hnorm (z : E) (hz : z ∈ closedBall x r) : ‖(f - F i) z‖ ≤ M / 2 :=
    (dist_eq_norm _ _).symm.trans_le (hi z hz).le
  have hmaps : MapsTo (f - F i) (ball y (r / 2)) (closedBall ((f - F i) y) M) := by
    intro z hz
    exact mem_closedBall.mpr ((dist_le_norm_add_norm _ _).trans
      ((add_le_add (hnorm z (hball hz)) (hnorm y hy')).trans_eq (add_halves M)))
  have hest := Complex.norm_fderiv_le_div_of_mapsTo_ball
    ((ha.differentiableOn.sub hi').mono (hball.trans hsub)) hmaps hr'
  rw [fderiv_sub (ha y (hsub hy')).differentiableAt
    (hi'.differentiableAt (hU.mem_nhds (hsub hy')))] at hest
  rw [dist_eq_norm]
  exact hest.trans_lt ((div_lt_iff₀ hr').mpr (mul_lt_mul_of_pos_right (half_lt_self hε) hr'))

/-- In a chart, joint convergence as the parameter tends along a nontrivial filter and the
point tends to any point of the domain suffices for holomorphy of the limit and convergence
of the differentials on every tangent vector. -/
theorem contDiffAt_and_tendsto_fderiv_apply_of_tendsto_prod (hU : IsOpen U)
    (hlim : ∀ y ∈ U, Tendsto (fun p : ι × E ↦ F p.1 p.2) (l ×ˢ 𝓝 y) (𝓝 (f y)))
    (hd : ∀ᶠ i in l, ∀ y ∈ U, DifferentiableAt ℂ (F i) y) {y : E} (hy : y ∈ U) :
    ContDiffAt ℂ ω f y ∧ ∀ v, Tendsto (fun i ↦ fderiv ℂ (F i) y v) l (𝓝 (fderiv ℂ f y v)) := by
  obtain ⟨ha, hl⟩ := analyticOnNhd_and_tendstoLocallyUniformlyOn_fderiv hU
    (locallyUniform_of_tendsto_prod hlim)
    (hd.mono fun _ hi z hz ↦ (hi z hz).differentiableWithinAt)
  exact ⟨(ha y hy).contDiffAt, fun v ↦
    ((ContinuousLinearMap.apply ℂ G v).continuous.tendsto _).comp (hl.tendsto_at hy)⟩

end LeanGeometry.Kahler
