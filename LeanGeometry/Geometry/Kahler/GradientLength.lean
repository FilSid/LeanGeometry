module

public import LeanGeometry.Geometry.Kahler.GradientVelocity
public import LeanGeometry.Geometry.Kahler.GradientTrajectory
public import LeanGeometry.Geometry.Kahler.GradientMonotonicity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-! # Gradient trajectory lengths in the shrinker metric

Nonnegative Ricci curvature bounds the squared gradient by Hamilton's
normalized potential. On bounded sublevels the curve has bounded speed
in the length metric used in shrinker completeness.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Bundle Manifold Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a b B : ℝ} {γ : ℝ → X} {U : Set ℝ}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n

/-- The distance estimate holds for any realization of the real metric
in the definition of completeness. Only the values of the trajectory on
its open time domain are used. -/
theorem edist_le_of_gradient_trajectory (hs : IsKahlerRicciShrinker w f a)
    (g : ContMDiffRiemannianMetric J ∞ E (TangentSpace J : X → Type _))
    (hg : g.inner = realMetricAt w)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (hb : ∀ x, 2 * a * (f x + b) = hs.positive.gradientSq f x + 2 * hs.positive.scalar x)
    (hU : IsOpen U) (hγ : hs.positive.IsGradientCurveOn f γ U)
    {s t : ℝ} (hst : s ≤ t) (hi : Icc s t ⊆ U) (hB : ∀ r ∈ Icc s t, f (γ r) ≤ B) :
    letI : RiemannianBundle (TangentSpace J : X → Type _) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (TangentSpace J : X → Type _) :=
      ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
    letI : EMetricSpace X := EMetricSpace.ofRiemannianMetric J X
    edist (γ s) (γ t) ≤ ENNReal.ofReal (√(2 * a * (B + b))) * ENNReal.ofReal (t - s) := by
  let : RiemannianBundle (TangentSpace J : X → Type _) := ⟨g.toRiemannianMetric⟩
  have hC : ContMDiffOn 𝓘(ℝ) J 1 γ (Icc s t) := by
    intro r hr
    exact (hs.positive.contMDiffAt_of_gradient_trajectory f (hγ r (hi hr)).1
      ((hU.eventually_mem (hi hr)).mono fun u hu ↦ (hγ u hu).2)).contMDiffWithinAt
  refine (riemannianEDist_le_pathELength hC rfl rfl hst).trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Icc, ← Real.volume_Icc, ← setLIntegral_const]
  refine setLIntegral_mono' measurableSet_Icc fun r hr ↦ ?_
  obtain ⟨hc,hd⟩ := hγ r (hi hr)
  rw [hs.positive.eNorm_mfderiv_of_gradient_trajectory g hg f hc hd]
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  have hl := mul_le_mul_of_nonneg_left (add_le_add_left (hB r hr) b)
    (mul_nonneg zero_le_two hs.scale_pos.le)
  linarith only [hl, hb (γ r), hs.positive.scalar_nonneg_of_ricci_nonneg hR (γ r)]

end LeanGeometry.Kahler.IsKahlerRicciShrinker
