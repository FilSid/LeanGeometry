module

import LeanGeometry.Bridges.Kahler.ShrinkerCoverComplete
import DifferentialGeometry.Geometry.Metric.Completeness
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T3Space X]
    [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [T3Space Y]

example
    {gX : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : X → Type _)}
    {gY : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : Y → Type _)}
    {p : Y → X} (hp : IsCoveringMap p) (hd : ContMDiff I I ∞ p)
    (hi : ∀ y (v w : TangentSpace I y),
      gY.inner y v w = gX.inner (p y) (mfderiv I I p y v) (mfderiv I I p y w))
    (hc : letI : RiemannianBundle (TangentSpace I : X → Type _) := ⟨gX.toRiemannianMetric⟩
          letI : IsContinuousRiemannianBundle E (TangentSpace I : X → Type _) :=
            ⟨⟨gX.inner, gX.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
          letI : EMetricSpace X := EMetricSpace.ofRiemannianMetric I X
          CompleteSpace X) :
    letI : RiemannianBundle (TangentSpace I : Y → Type _) := ⟨gY.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (TangentSpace I : Y → Type _) :=
      ⟨⟨gY.inner, gY.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
    letI : EMetricSpace Y := EMetricSpace.ofRiemannianMetric I Y
    CompleteSpace Y :=
  completeSpace_of_isometric_cover (gX := gX) (gY := gY) hp hd hi hc

assert_no_sorry LeanGeometry.Kahler.completeSpace_of_isometric_cover

open DifferentialGeometry

example [FiniteDimensional ℝ E] [SigmaCompactSpace X] [SigmaCompactSpace Y]
    {gX : SmoothRiemannianMetric I X} {gY : SmoothRiemannianMetric I Y}
    {p : Y → X} (hp : IsCoveringMap p) (hd : ContMDiff I I ∞ p)
    (hi : ∀ y (v w : TangentSpace I y),
      gY.inner y v w = gX.inner (p y) (mfderiv I I p y v) (mfderiv I I p y w))
    (hc : RiemannianMetricComplete gX) :
    RiemannianMetricComplete gY :=
  ⟨completeSpace_of_isometric_cover (gX := gX) (gY := gY) hp hd hi hc.complete⟩
