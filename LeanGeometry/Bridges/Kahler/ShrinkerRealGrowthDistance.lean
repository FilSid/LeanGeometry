module

public import LeanGeometry.Bridges.Kahler.ShrinkerRealGrowth
public import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff
import Mathlib.Tactic.Linarith

/-! # Distance growth of the shifted potential

On the complete metric, Hopf–Rinow supplies minimizing geodesics to every
other point. The two-sided radius bound then excludes short segments
outside a single sublevel of the shifted potential.
-/

public section
namespace LeanGeometry.Kahler

open Bundle Manifold Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : M → ℝ} {a b : ℝ}

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem exists_growth_segments (hc : RiemannianMetricComplete g)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (ha : 0 < a) (hp : ∀ x, 0 < f x + b)
    (he : ∀ x (v : TangentSpace I x), ricciTensor g x v v + hessFun g f x v v =
      a * g.inner x v v)
    (hb : ∀ (γ : ℝ → M) (t : ℝ), MDifferentiableAt 𝓘(ℝ) I γ t →
      g.inner (γ t) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) = 1 →
      (deriv (f ∘ γ) t) ^ 2 ≤ 2 * a * (f (γ t) + b)) (p : M) :
    ∃ C : ℝ, 0 < C ∧ √(2 * (f p + b) / a) ≤ C ∧ ∀ x : M, p ≠ x →
      ∃ (γ : ℝ → M) (R : ℝ), γ 0 = p ∧ γ R = x ∧ (riemannianEDistOf g p x).toReal = R ∧
        ContMDiff 𝓘(ℝ) I ∞ γ ∧ (∀ t ∈ Icc 0 R,
          g.inner (γ t) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) = 1) ∧
        |√(2 * (f x + b) / a) - R| ≤ C ∧
        ∀ t ∈ Icc 1 R, |2 * (f (γ t) + b) / (a * t) - t| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_growth_on_minimizing_geodesics g hf ha hp he hb p
  refine ⟨max C (√(2 * (f p + b) / a)), hC.trans_le (le_max_left _ _), le_max_right _ _, ?_⟩
  intro x hx
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hc.complete
  have hnorm : IsMetricNorm g := isMetricNorm_of_smoothRiemannianMetric g
  obtain ⟨γ, R, hR, h₀, h₁, hγ, hg, hu, hm, hd⟩ :=
    exists_smooth_unit_speed_minimizing_geodesic_between_points_of_ne g hnorm p x hx
  obtain ⟨hr, hq⟩ := hbound γ R h₀ hR.le hγ (hg.isGeodesicOn _) hm (fun t _ ↦ hu t)
  refine ⟨γ, R, h₀, h₁, ?_, hγ, fun t _ ↦ hu t, ?_,
    fun t ht ↦ (hq t ht).trans (le_max_left _ _)⟩
  · change (riemannianEDist I p x).toReal = R
    rw [hd, ENNReal.toReal_ofReal hR.le]
  · rw [← h₁]
    exact (hr R (right_mem_Icc.mpr hR.le)).trans (le_max_left _ _)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
/-- The normalized square root of the shifted potential differs from
distance to a fixed point by a uniformly bounded amount. -/
theorem exists_sqrt_growth_of_real_shrinker (hc : RiemannianMetricComplete g)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (ha : 0 < a) (hp : ∀ x, 0 < f x + b)
    (he : ∀ x (v : TangentSpace I x), ricciTensor g x v v + hessFun g f x v v =
      a * g.inner x v v)
    (hb : ∀ (γ : ℝ → M) (t : ℝ), MDifferentiableAt 𝓘(ℝ) I γ t →
      g.inner (γ t) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) = 1 →
      (deriv (f ∘ γ) t) ^ 2 ≤ 2 * a * (f (γ t) + b)) (p : M) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : M,
      |√(2 * (f x + b) / a) - (riemannianEDistOf g p x).toReal| ≤ C := by
  obtain ⟨C, hC, h₀, hs⟩ := exists_growth_segments hc hf ha hp he hb p
  refine ⟨C, hC, fun x ↦ ?_⟩
  by_cases h : p = x
  · subst x
    rwa [riemannianEDistOf_self, ENNReal.toReal_zero, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
  obtain ⟨_, _, _, _, hd, _, _, hr, _⟩ := hs x h
  rwa [hd]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
/-- For all sufficiently high values of the shifted potential, one can
choose a smooth unit-speed segment from p of length at least one. The
quotient estimate holds with the same constant on all such segments. -/
theorem exists_long_minimizing_geodesics_of_real_shrinker (hc : RiemannianMetricComplete g)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (ha : 0 < a) (hp : ∀ x, 0 < f x + b)
    (he : ∀ x (v : TangentSpace I x), ricciTensor g x v v + hessFun g f x v v =
      a * g.inner x v v)
    (hb : ∀ (γ : ℝ → M) (t : ℝ), MDifferentiableAt 𝓘(ℝ) I γ t →
      g.inner (γ t) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) = 1 →
      (deriv (f ∘ γ) t) ^ 2 ≤ 2 * a * (f (γ t) + b)) (p : M) :
    ∃ B C : ℝ, 0 < C ∧ ∀ x : M, B ≤ f x + b →
      ∃ (γ : ℝ → M) (R : ℝ), γ 0 = p ∧ γ R = x ∧ 1 ≤ R ∧
        ContMDiff 𝓘(ℝ) I ∞ γ ∧ (∀ t ∈ Icc 0 R,
          g.inner (γ t) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) = 1) ∧
        ∀ t ∈ Icc 1 R, |2 * (f (γ t) + b) / (a * t) - t| ≤ C := by
  obtain ⟨C, hC, h₀, hs⟩ := exists_growth_segments hc hf ha hp he hb p
  refine ⟨a * (C + 1) ^ 2 / 2, C, hC, fun x hx ↦ ?_⟩
  have hl : C + 1 ≤ √(2 * (f x + b) / a) :=
    Real.le_sqrt_of_sq_le ((le_div_iff₀ ha).mpr (by linarith only [hx]))
  have hne : p ≠ x := by
    rintro rfl
    linarith only [h₀, hl]
  obtain ⟨γ, R, hstart, hend, _, hγ, hu, hr, hq⟩ := hs x hne
  exact ⟨γ, R, hstart, hend, by linarith only [hl, (abs_le.mp hr).2], hγ, hu, hq⟩

end LeanGeometry.Kahler
