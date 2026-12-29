module

public import LeanGeometry.Bridges.Kahler.ShrinkerRealGeodesic
public import DifferentialGeometry.Geometry.Metric.Completeness
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff

/-! # Properness from the real soliton equation and a first derivative bound

Minimizing geodesics joining two points in a fixed sublevel have uniformly
bounded length. The resulting closed ball is compact by Hopf–Rinow.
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

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
/-- A complete real gradient shrinker with a positive shift satisfying
the Hamilton gradient bound has a proper potential. -/
theorem isProperMap_of_real_shrinker {g : SmoothRiemannianMetric I M}
    (hc : RiemannianMetricComplete g) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {a b : ℝ} (ha : 0 < a) (hp : ∀ x, 0 < f x + b)
    (he : ∀ x (v : TangentSpace I x), ricciTensor g x v v + hessFun g f x v v =
      a * g.inner x v v)
    (hb : ∀ (γ : ℝ → M) (t : ℝ), MDifferentiableAt 𝓘(ℝ) I γ t →
      g.inner (γ t) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) = 1 →
      (deriv (f ∘ γ) t) ^ 2 ≤ 2 * a * (f (γ t) + b)) :
    IsProperMap f := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hc.complete
  have hnorm : IsMetricNorm g := isMetricNorm_of_smoothRiemannianMetric g
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hf.continuous, fun K hK ↦ ?_⟩
  obtain ⟨B, hB⟩ := hK.bddAbove
  let A := max (f p + b) (B + b)
  let R := Real.sqrt (2430 * ((Module.finrank ℝ E - 1 : ℝ) + 4 * A) / a)
  refine (hc.closedEBall_isCompact p R).of_isClosed_subset (hK.isClosed.preimage hf.continuous) ?_
  intro q hq
  change riemannianEDistOf g p q ≤ ENNReal.ofReal R
  by_cases h : p = q
  · rw [h, riemannianEDistOf_self]
    exact bot_le
  obtain ⟨γ, L, hL, h₀, h₁, hγ, hg, hu, hm, hd⟩ :=
    exists_smooth_unit_speed_minimizing_geodesic_between_points_of_ne g hnorm p q h
  have hlen := sq_length_le_of_minimizing_geodesic g hγ hL (hg.isGeodesicOn _) hm
    (fun t _ ↦ hu t) hf ha (fun t _ ↦ hp (γ t))
    (fun t _ ↦ hb γ t (hγ.mdifferentiable (by simp) t) (hu t))
    (fun t _ ↦ (he (γ t) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ))).trans (by rw [hu t, mul_one]))
    (show f (γ 0) + b ≤ A by rw [h₀]; exact le_max_left _ _)
    (show f (γ L) + b ≤ A by
      rw [h₁]
      exact (add_le_add_left (hB hq) b).trans (le_max_right _ _))
  change riemannianEDist I p q ≤ _
  rw [hd]
  apply ENNReal.ofReal_le_ofReal
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀ ha).mpr (by rw [mul_comm]; exact hlen))

end LeanGeometry.Kahler
