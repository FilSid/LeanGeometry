module

public import LeanGeometry.Geometry.Kahler.GradientContinuation
public import LeanGeometry.Geometry.Kahler.GradientVelocity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Completeness of a bounded gradient

A bound for the squared gradient bounds the speed in the length metric
of the complete Kähler form. Each finite endpoint of a trajectory has a
limit. The chart continuation theorem then gives trajectories for all
real times.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Bundle Manifold Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal NNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private theorem bounded_speed (hw : IsPositiveForm w) (p : FunR)
    (g : ContMDiffRiemannianMetric J ∞ E (TangentSpace J : X → Type _))
    (hg : g.inner = realMetricAt w) {B : ℝ} (hp : ∀ x, hw.gradientSq p x ≤ B)
    {U : Set ℝ} {γ : ℝ → X} (ho : IsOpen U) (hI : OrdConnected U)
    (hγ : hw.IsGradientCurveOn p γ U) {s t : ℝ} (hs : s ∈ U) (ht : t ∈ U) (hst : s ≤ t) :
    letI : RiemannianBundle (TangentSpace J : X → Type _) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (TangentSpace J : X → Type _) :=
      ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
    letI : EMetricSpace X := EMetricSpace.ofRiemannianMetric J X
    edist (γ s) (γ t) ≤ ENNReal.ofReal (√B) * ENNReal.ofReal (t - s) := by
  let : RiemannianBundle (TangentSpace J : X → Type _) := ⟨g.toRiemannianMetric⟩
  have hi := hI.out hs ht
  have hC : ContMDiffOn 𝓘(ℝ) J 1 γ (Icc s t) := by
    intro r hr
    exact (hw.contMDiffAt_of_gradient_trajectory p (hγ r (hi hr)).1
      ((ho.eventually_mem (hi hr)).mono fun u hu ↦ (hγ u hu).2)).contMDiffWithinAt
  refine (riemannianEDist_le_pathELength hC rfl rfl hst).trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Icc, ← Real.volume_Icc, ← setLIntegral_const]
  refine setLIntegral_mono' measurableSet_Icc fun r hr ↦ ?_
  obtain ⟨hc,hd⟩ := hγ r (hi hr)
  rw [hw.eNorm_mfderiv_of_gradient_trajectory g hg p hc hd]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hp _))

/-- A bounded gradient on a complete Kähler metric has a global
integral curve through every point. -/
theorem IsPositiveForm.exists_global_gradient_curve_of_bounded (hw : IsPositiveForm w)
    (hc : IsCompleteMetric w) (p : FunR) {B : ℝ} (hp : ∀ x, hw.gradientSq p x ≤ B) (x : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ hw.IsGradientCurveOn p γ univ := by
  apply hw.exists_global_gradient_curve_of_tendsto p x
  intro U γ ho hI _ hγ t ht
  obtain ⟨g,hg,hcomp⟩ := hc
  let : RiemannianBundle (TangentSpace J : X → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace J : X → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace X := EMetricSpace.ofRiemannianMetric J X
  let : CompleteSpace X := hcomp
  let K : ℝ≥0 := Real.toNNReal (√B)
  have he (s r : ℝ) (hs : s ∈ U) (hr : r ∈ U) (hsr : s ≤ r) :
      edist (γ s) (γ r) ≤ K * edist s r := by
    rw [edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsr), neg_sub]
    exact bounded_speed hw p g hg hp ho hI hγ hs hr hsr
  have hl : LipschitzOnWith K γ U := by
    intro s hs r hr
    rcases le_total s r with h | h
    · exact he s r hs hr h
    · rw [edist_comm, edist_comm s]
      exact he r s hr hs h
  have hn := mem_closure_iff_nhdsWithin_neBot.mp ht
  apply cauchy_map_iff_exists_tendsto.mp
  have hu : Cauchy (𝓝[U] t) := cauchy_nhds.mono nhdsWithin_le_nhds
  exact hu.map_of_le hl.uniformContinuousOn (le_principal_iff.mpr self_mem_nhdsWithin)

end LeanGeometry.Kahler
