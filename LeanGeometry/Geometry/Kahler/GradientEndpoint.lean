module

public import LeanGeometry.Geometry.Kahler.GradientLength
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Limits of gradient trajectories at finite endpoints

The potential is increasing along a gradient trajectory, whereas its
Hamilton normalization times the exponential correcting the shrinker
scale is decreasing. These inequalities bound the speed on times
bounded above. Completeness then gives a limit at every finite endpoint
of an open interval of existence.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Bundle Manifold Set Filter
open scoped ContDiff Topology ENNReal NNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a b : ℝ} {γ : ℝ → X} {U : Set ℝ}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n

private theorem gradient_deriv (hs : IsKahlerRicciShrinker w f a)
    (hγ : hs.positive.IsGradientCurveOn f γ U) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun s ↦ f (γ s)) (hs.positive.gradientSq f (γ t)) t := by
  let e := achart V (γ t)
  have hx : γ t ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have h := ((smooth_in_chart f e hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    t ((hγ t ht).2 e hx)
  rw [← hs.positive.chartGradient_pairing f e hz, ← hs.positive.gradientSq_apply f e hz,
    e.val.left_inv hx] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [(hγ t ht).1.eventually (e.val.open_source.eventually_mem hx)] with s hs'
  exact congrArg f (e.val.left_inv hs').symm

private theorem gradient_sublevel (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (hb : ∀ x, 2 * a * (f x + b) = hs.positive.gradientSq f x + 2 * hs.positive.scalar x)
    (hn : ∀ x, 0 ≤ f x + b) (hI : OrdConnected U) (h0 : 0 ∈ U)
    (hγ : hs.positive.IsGradientCurveOn f γ U) (R : ℝ) :
    ∃ B, ∀ r ∈ U, r ≤ R → f (γ r) ≤ B := by
  let F := fun t ↦ Real.exp (-2 * a * t) * (f (γ t) + b)
  have hf : MonotoneOn (fun t ↦ f (γ t)) U :=
    monotoneOn_of_hasDerivWithinAt_nonneg hI.convex
      (fun t ht ↦ (hs.gradient_deriv hγ ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hs.gradient_deriv hγ (interior_subset ht)).hasDerivWithinAt)
      (fun t _ ↦ hs.positive.gradientSq_nonneg f (γ t))
  have hd (t) (ht : t ∈ U) :
      HasDerivAt F (-2 * Real.exp (-2 * a * t) * hs.positive.scalar (γ t)) t := by
    convert ((hasDerivAt_id' t).const_mul (-2 * a)).exp.mul
      ((hs.gradient_deriv hγ ht).add_const b) using 1
    have hh := congrArg (fun z : ℝ ↦ Real.exp (-2 * a * t) * z) (hb (γ t))
    linarith only [hh]
  have hF : AntitoneOn F U :=
    antitoneOn_of_hasDerivWithinAt_nonpos hI.convex
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t _ ↦ mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.exp_pos _).le)
        (hs.positive.scalar_nonneg_of_ricci_nonneg hR (γ t)))
  refine ⟨max (f (γ 0)) (Real.exp (2 * a * R) * (f (γ 0) + b) - b), fun r hr hrR ↦ ?_⟩
  rcases le_total r 0 with h | h
  · exact (hf hr h0 h).trans (le_max_left _ _)
  refine le_max_of_le_right (le_sub_iff_add_le.mpr ?_)
  have hr' := hF h0 hr h
  simp only [F, mul_zero, Real.exp_zero, inv_one, one_mul, neg_mul, Real.exp_neg] at hr'
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mp hr' |>.trans
    (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrR (mul_nonneg zero_le_two hs.scale_pos.le)))
      (hn _))

/-- A gradient trajectory on an open interval containing zero has a
one-sided limit at each finite endpoint. The chart equation imposes no
conditions on the original function outside the interval. -/
theorem exists_tendsto_of_gradient_trajectory [PreconnectedSpace X]
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (hU : IsOpen U) (hI : OrdConnected U) (h0 : 0 ∈ U)
    (hγ : hs.positive.IsGradientCurveOn f γ U) :
    ∀ t ∈ closure U, ∃ y : X, Tendsto γ (𝓝[U] t) (𝓝 y) := by
  obtain ⟨b,hb,hn,_⟩ := hs.exists_local_monotonicity hR
  obtain ⟨g,hg,hcomp⟩ := hs.complete
  let : RiemannianBundle (TangentSpace J : X → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace J : X → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace X := EMetricSpace.ofRiemannianMetric J X
  let : CompleteSpace X := hcomp
  intro t ht
  let R := t + 1
  obtain ⟨B,hB⟩ := hs.gradient_sublevel hR hb hn hI h0 hγ R
  let K : ℝ≥0 := Real.toNNReal (√(2 * a * (B + b)))
  have he (s r : ℝ) (hs' : s ∈ U ∩ Iic R) (hr : r ∈ U ∩ Iic R) (hsr : s ≤ r) :
      edist (γ s) (γ r) ≤ K * edist s r := by
    rw [edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsr), neg_sub]
    exact hs.edist_le_of_gradient_trajectory g hg hR hb hU hγ hsr (hI.out hs'.1 hr.1)
      (fun p hp ↦ hB p (hI.out hs'.1 hr.1 hp) (hp.2.trans hr.2))
  have hl : LipschitzOnWith K γ (U ∩ Iic R) := by
    intro s hs' r hr
    rcases le_total s r with h | h
    · exact he s r hs' hr h
    · rw [edist_comm, edist_comm s]
      exact he r s hr hs' h
  have hne := mem_closure_iff_nhdsWithin_neBot.mp ht
  apply cauchy_map_iff_exists_tendsto.mp
  have hu : Cauchy (𝓝[U] t) := cauchy_nhds.mono nhdsWithin_le_nhds
  exact hu.map_of_le hl.uniformContinuousOn (le_principal_iff.mpr
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds
      (show t < R from lt_add_one _)))))

end LeanGeometry.Kahler.IsKahlerRicciShrinker
