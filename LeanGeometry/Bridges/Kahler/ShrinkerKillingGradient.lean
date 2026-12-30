module

public import LeanGeometry.Geometry.Kahler.GradientContinuation
public import LeanGeometry.Geometry.Kahler.RicciShrinker
import LeanGeometry.Geometry.Kahler.GradientVelocity
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Complete gradient trajectories under an affine bound on squared speed

For a shrinker the Hamilton identity gives an affine upper bound on the
squared speed from scalar nonnegativity. Grönwall's inequality bounds it
forward on finite time intervals and monotonicity bounds it backward.
The length estimate gives convergence at each finite endpoint.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Bundle Manifold Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal NNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a b : ℝ} {γ : ℝ → X} {U : Set ℝ}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The potential increases at its squared gradient speed, also on a
trajectory which is only defined on a time interval. -/
theorem IsGradientCurveOn.hasDerivAt_potential {hw : IsPositiveForm w}
    (hγ : hw.IsGradientCurveOn f γ U) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun s ↦ f (γ s)) (hw.gradientSq f (γ t)) t := by
  let e := achart V (γ t)
  have hx : γ t ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have h := ((smooth_in_chart f e hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    t ((hγ t ht).2 e hx)
  rw [← hw.chartGradient_pairing f e hz, ← hw.gradientSq_apply f e hz, e.val.left_inv hx] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [(hγ t ht).1.eventually (e.val.open_source.eventually_mem hx)] with s hs
  exact congrArg f (e.val.left_inv hs).symm

private theorem gradientSq_bounded {hw : IsPositiveForm w} (ha : 0 ≤ a)
    (hb : ∀ x, hw.gradientSq f x ≤ a * f x + b)
    (hI : OrdConnected U) (h₀ : 0 ∈ U) (hγ : hw.IsGradientCurveOn f γ U) (R : ℝ) :
    ∃ B, ∀ t ∈ U, t ≤ R → hw.gradientSq f (γ t) ≤ B := by
  let F := fun t ↦ a * f (γ t) + b
  have hp (t) : 0 ≤ F t := (hw.gradientSq_nonneg f _).trans (hb _)
  have hd (t) (ht : t ∈ U) : HasDerivAt F (a * hw.gradientSq f (γ t)) t :=
    ((hγ.hasDerivAt_potential ht).const_mul a).add_const b
  have hF : MonotoneOn F U :=
    monotoneOn_of_hasDerivWithinAt_nonneg hI.convex
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t _ ↦ mul_nonneg ha (hw.gradientSq_nonneg f _))
  have hm := gronwallBound_mono (hp 0) le_rfl ha
  refine ⟨gronwallBound (F 0) a 0 (max 0 R), fun t ht htR ↦ (hb _).trans ?_⟩
  change F t ≤ _
  rcases le_total t 0 with h | h
  · refine (hF ht h₀ h).trans ?_
    simpa only [gronwallBound_x0] using hm (le_max_left 0 R)
  have hu := hI.out h₀ ht
  have hi := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := F) (f' := fun s ↦ a * hw.gradientSq f (γ s)) (δ := F 0) (K := a) (ε := 0)
    (fun s hs ↦ (hd s (hu hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (hu (Ico_subset_Icc_self hs))).hasDerivWithinAt)
    (by rw [Real.norm_eq_abs, abs_of_nonneg (hp 0)])
    (fun s _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha (hw.gradientSq_nonneg f _)),
        Real.norm_eq_abs, abs_of_nonneg (hp s), add_zero]
      exact mul_le_mul_of_nonneg_left (hb _) ha) t (right_mem_Icc.mpr h)
  rw [Real.norm_eq_abs, abs_of_nonneg (hp t), sub_zero] at hi
  exact hi.trans (hm (le_max_of_le_right htR))

/-- An affine upper bound on squared gradient speed with nonnegative
slope gives complete gradient trajectories on a complete Kähler metric. -/
theorem exists_global_gradient_curve_of_gradientSq_le [T3Space X] (hw : IsPositiveForm w)
    (hc : IsCompleteMetric w) (f : FunR) (ha : 0 ≤ a)
    (hb : ∀ x, hw.gradientSq f x ≤ a * f x + b) (x : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ hw.IsGradientCurveOn f γ univ := by
  apply hw.exists_global_gradient_curve_of_tendsto f x
  intro U γ hU hI h₀ hγ t ht
  obtain ⟨g,hg,hcomp⟩ := hc
  let : RiemannianBundle (TangentSpace J : X → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace J : X → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace X := EMetricSpace.ofRiemannianMetric J X
  let : CompleteSpace X := hcomp
  let R := t + 1
  obtain ⟨B,hB⟩ := gradientSq_bounded ha hb hI h₀ hγ R
  let K : ℝ≥0 := Real.toNNReal (√B)
  have he (s r : ℝ) (hs : s ∈ U ∩ Iic R) (hr : r ∈ U ∩ Iic R) (hsr : s ≤ r) :
      edist (γ s) (γ r) ≤ K * edist s r := by
    rw [edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsr), neg_sub]
    have hi := hI.out hs.1 hr.1
    have hC : ContMDiffOn 𝓘(ℝ) J 1 γ (Icc s r) := by
      intro p hp
      exact (hw.contMDiffAt_of_gradient_trajectory f (hγ p (hi hp)).1
        ((hU.eventually_mem (hi hp)).mono fun u hu ↦ (hγ u hu).2)).contMDiffWithinAt
    refine (riemannianEDist_le_pathELength hC rfl rfl hsr).trans ?_
    rw [pathELength_eq_lintegral_mfderiv_Icc, ← Real.volume_Icc, ← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_Icc fun p hp ↦ ?_
    obtain ⟨hc',hd⟩ := hγ p (hi hp)
    rw [hw.eNorm_mfderiv_of_gradient_trajectory g hg f hc' hd]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hB p (hi hp) (hp.2.trans hr.2)))
  have hl : LipschitzOnWith K γ (U ∩ Iic R) := by
    intro s hs r hr
    rcases le_total s r with h | h
    · exact he s r hs hr h
    · rw [edist_comm, edist_comm s]
      exact he r s hr hs h
  have hn := mem_closure_iff_nhdsWithin_neBot.mp ht
  apply cauchy_map_iff_exists_tendsto.mp
  have hu : Cauchy (𝓝[U] t) := cauchy_nhds.mono nhdsWithin_le_nhds
  exact hu.map_of_le hl.uniformContinuousOn (le_principal_iff.mpr
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds
      (show t < R from lt_add_one _)))))

end LeanGeometry.Kahler.IsPositiveForm
