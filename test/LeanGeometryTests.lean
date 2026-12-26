module

import LeanGeometry
import LeanGeometryTests.PaperLibSmoke
import LeanGeometryTests.ImmersionMeanCurvature
import LeanGeometryTests.GrassmannianCompat
import LeanGeometryTests.RectifiableCompat
import LeanGeometryTests.TangentPlane
import LeanGeometryTests.TangentTransfer
import LeanGeometryTests.TangentConeCompat
import LeanGeometryTests.HalfPlaneTangent
import LeanGeometryTests.VarifoldVariation
import LeanGeometryTests.DensityCompat
import LeanGeometryTests.LocalBrakke
import LeanGeometryTests.BrakkeCompat
import LeanGeometryTests.FixedTimeSlice
import LeanGeometryTests.SliceRectifiability
import LeanGeometryTests.PlaneVarifold
import LeanGeometryTests.BrakkePlane
import LeanGeometryTests.BrakkeMultiplicity
import LeanGeometryTests.IlmanenSmoothImmersion
import LeanGeometryTests.IlmanenFlow
import LeanGeometryTests.IlmanenFlowLocal
import LeanGeometryTests.IlmanenSlicewise
import LeanGeometryTests.IlmanenStationaryPlane
import LeanGeometryTests.IlmanenRectifiable
import LeanGeometryTests.IlmanenIntegralBlowup
import LeanGeometryTests.IlmanenCrossing
import LeanGeometryTests.IlmanenSlicewiseBlowup
import LeanGeometryTests.IlmanenGraphLocus
import LeanGeometryTests.IlmanenSmoothGraphs
import LeanGeometryTests.IlmanenMaterialCuts
import LeanGeometryTests.IlmanenEmbeddedCuts
import LeanGeometryTests.IlmanenComponents
import LeanGeometryTests.IlmanenUnitComponents
import LeanGeometryTests.IlmanenUnitComponentGraphs
import LeanGeometryTests.QValued
import LeanGeometryTests.ToolchainMigration
import LeanGeometryTests.QValuedTrace
import LeanGeometryTests.QValuedGradients
import LeanGeometryTests.QValuedCircle
import LeanGeometryTests.QValuedIntrinsicMetric
import LeanGeometryTests.QValuedMorrey
import LeanGeometryTests.QValuedHomotopy
import LeanGeometryTests.QValuedEmbeddedTrace
import LeanGeometryTests.QValuedMaximum
import LeanGeometryTests.QValuedWhitney
import LeanGeometryTests.QValuedRellich
import LeanGeometryTests.QValuedCube
import LeanGeometryTests.QValuedSplitting
import LeanGeometryTests.QValuedApprox
import LeanGeometryTests.QValuedSupercritical
import LeanGeometryTests.QValuedCircleEnergy
import LeanGeometryTests.QValuedComplexEnergy
import LeanGeometryTests.QValuedFlatTrace
import LeanGeometryTests.QValuedTraceAll
import LeanGeometryTests.QValuedApproxDiff
import LeanGeometryTests.QValuedPoincare
import LeanGeometryTests.QValuedPoincareManifold
import LeanGeometryTests.QValuedRootInterior
import LeanGeometryTests.QValuedRootTrace
import LeanGeometryTests.QValuedHarmonicCenter
import LeanGeometryTests.QValuedPlanar
import LeanGeometryTests.QValuedPlanarBall
import LeanGeometryTests.QValuedCusp
import LeanGeometryTests.QValuedSphereMeasure
import LeanGeometryTests.QValuedVariation
import LeanGeometryTests.QValuedSlices
import LeanGeometryTests.QValuedSlicingEnergy
import LeanGeometryTests.QValuedFrequency
import LeanGeometryTests.QValuedFrequencyClosed
import LeanGeometryTests.QValuedAngular
import LeanGeometryTests.QValuedAnnulus
import LeanGeometryTests.QValuedHomogeneity
import LeanGeometryTests.QValuedEnergyDecay
import LeanGeometryTests.QValuedSphereSlicing
import LeanGeometryTests.QValuedMinCompact
import LeanGeometryTests.QValuedSphereFilling
import LeanGeometryTests.QValuedAnnulusPaste
import LeanGeometryTests.QValuedSmallFilling
import LeanGeometryTests.QValuedHighComparison
import LeanGeometryTests.QValuedBlowups
import LeanGeometryTests.QValuedCylindrical
import LeanGeometryTests.QValuedUniformCenter
import LeanGeometryTests.QValuedCylinder
import LeanGeometryTests.QValuedTwoRay
import LeanGeometryTests.QValuedPlanarCollapse
import LeanGeometryTests.QValuedUniformComparison
import LeanGeometryTests.QValuedSingular
import LeanGeometryTests.QValuedBranch
import LeanGeometryTests.QValuedClassification
import LeanGeometryTests.QValuedRateCounterexample
import LeanGeometryTests.QValuedRadialTrace
import LeanGeometryTests.QValuedCollapseDimension
import LeanGeometryTests.QValuedCubeWeights
import LeanGeometryTests.QValuedHomogeneityTrace
import LeanGeometryTests.QValuedCubeExtension
import LeanGeometryTests.QValuedPlanarRate
import LeanGeometryTests.QValuedIntrinsicCylinder
import LeanGeometryTests.QValuedIntrinsicShell
import LeanGeometryTests.QValuedRollReverse
import LeanGeometryTests.QValuedBranchConformal
import LeanGeometryTests.QValuedBranchSplit
import LeanGeometryTests.QValuedRegularSupport
import LeanGeometryTests.QValuedIsolatedInduction
import LeanGeometryTests.QValuedPlanarTangent
import LeanGeometryTests.QValuedIsolated
import LeanGeometryTests.QValuedTangentRepresentatives
import LeanGeometryTests.QValuedLineInterpolation
import LeanGeometryTests.QValuedLinePointwise
import LeanGeometryTests.QValuedCubeFilling
import LeanGeometryTests.QValuedCubeLine
import LeanGeometryTests.QValuedMixedTrace
import LeanGeometryTests.QValuedWeakTraceExponent
import LeanGeometryTests.QValuedLineRigidity
import LeanGeometryTests.QValuedIntegration
import LeanGeometryTests.GaussianChartRegularity
import LeanGeometryTests.MCFBasicOnly
import LeanGeometryTests.MaterialLegacy
import LeanGeometryTests.SubmanifoldVariation
import LeanGeometryTests.VarifoldSurface
import LeanGeometryTests.BrakkeShrinker
import LeanGeometryTests.QValuedDirichletOnly
import LeanGeometryTests.MCFTopicOnly
import LeanGeometryTests.MCFDensityOnly
import LeanGeometryTests.MCFMonotonicityOnly
import LeanGeometryTests.MCFLegacyFlow
import LeanGeometryTests.MCFLegacyGaussian
import LeanGeometryTests.IlmanenTheorem4
import LeanGeometryTests.IlmanenTheorem1
import LeanGeometryTests.IlmanenTheorem2
import Mathlib.Util.AssertNoSorry

/-! Downstream applications of the local and upstream APIs exported by `LeanGeometry`. -/

example (p : ℤ × ℤ) : (Int.pred (Int.succ p.1), p.2) = p :=
  LeanGeometry.undoUnitHorizontalTranslation p

example {X : Type*} [PseudoMetricSpace X] {c x y : X} {r : ℝ}
    (hx : x ∈ Metric.closedBall c r) (hy : y ∈ Metric.closedBall c r) :
    dist x y ≤ 2 * r :=
  LeanGeometry.dist_le_two_mul_of_mem_closedBall hx hy

assert_no_sorry LeanGeometry.undoUnitHorizontalTranslation
assert_no_sorry LeanGeometry.dist_le_two_mul_of_mem_closedBall

open scoped Manifold Bundle

-- Transfer an ambient norm bound to the canonical Riemannian tangent norm.
example {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {x : F}
    (v : TangentSpace 𝓘(ℝ, F) x) {r : ℝ} (h : ‖NormedSpace.fromTangentSpace x v‖ ≤ r) :
    ‖v‖ ≤ r :=
  norm_tangentSpace_vectorSpace.trans_le h

-- Evaluate the torsion tensor of the Levi-Civita connection on two tangent vectors.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ E]
    {x : M} (u v : TangentSpace I x) :
    (CovariantDerivative.leviCivitaConnection I M).torsion x u v = 0 := by
  rw [CovariantDerivative.torsion_leviCivitaConnection_eq_zero]
  rfl

assert_no_sorry norm_tangentSpace_vectorSpace
assert_no_sorry CovariantDerivative.torsion_leviCivitaConnection_eq_zero

open scoped ContDiff

-- Squaring a tangent vector's length recovers the metric's quadratic form.
example {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    (Real.sqrt (g.inner x v v)) ^ 2 = g.inner x v v :=
  Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg g x v)

-- Evaluate the trivial bundle connection in a specified tangent direction.
example {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (σ : M → F) (x : M) (v : TangentSpace I x) :
    CovariantDerivative.trivial (I := I) (M := M) F σ x v = mvfderiv (I := I) σ x v := by
  rw [CovariantDerivative.trivial_apply]

assert_no_sorry DifferentialGeometry.metric_inner_self_nonneg
assert_no_sorry Real.sq_sqrt
assert_no_sorry CovariantDerivative.trivial_apply
assert_no_sorry CovariantDerivative.trivial_contMDiff

-- This cannot use TauCeti's real C² instance: the field is arbitrary and only C¹ is assumed.
example {𝕜 E H M F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (n : ℕ∞ω) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (CovariantDerivative.trivial (I := I) (M := M) F) n :=
  inferInstance


assert_no_sorry LeanGeometry.Huisken1990.CompactFlowAtlas.gaussianArea_derivative
assert_no_sorry LeanGeometry.Huisken1990.CompactFlowAtlas.rescaledArea_derivative

namespace HuiskenMonotonicityTests
open LeanGeometry.Huisken1990 MeasureTheory Set
open scoped Manifold InnerProductSpace ContDiff

variable {n : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) P]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ P] [CompactSpace P] [T2Space P]
  [MeasurableSpace P] [BorelSpace P] [Nonempty P] {U : Set ℝ}

example (A : SmoothHypersurfaceFlow n P U 0) (hU : IsOpen U)
    {t₀ t : ℝ} (ht : t ∈ U) (ht₀ : t < t₀) :
    HasDerivAt (fun u ↦ ∫ p, backwardGaussian n t₀ (A.position (u,p)) u ∂(A.inducedArea u))
      (-(∫ p, backwardGaussian n t₀ (A.position (t,p)) t *
        (A.mean (t,p) - (2 * (t₀-t))⁻¹ * ⟪A.position (t,p),A.normal (t,p)⟫_ℝ)^2
        ∂(A.inducedArea t))) t :=
  A.gaussianArea_derivative hU ht ht₀

example (A : SmoothHypersurfaceFlow n P U 1) (hU : IsOpen U)
    {s : ℝ} (hs : s ∈ U) :
    HasDerivAt (fun v ↦ ∫ p, rescaledGaussian (A.position (v,p)) ∂(A.inducedArea v))
      (-(∫ p, rescaledGaussian (A.position (s,p)) *
        (A.mean (s,p) - ⟪A.position (s,p),A.normal (s,p)⟫_ℝ)^2 ∂(A.inducedArea s))) s :=
  A.rescaledArea_derivative hU hs

example (A : SmoothHypersurfaceFlow n P U 0)
    (hU : IsOpen U) (T s : ℝ) (ht : PaperRescaling.materialTime T s ∈ U) :
    let F := PaperRescaling.position T (fun t p ↦ A.position (t,p))
    let H := PaperRescaling.meanCurvature T (fun t p ↦ A.mean (t,p))
    let C := (classicalMaterialCover n P).coords
    HasDerivAt (fun v ↦ ∫ p, rescaledGaussian (F v p) ∂(C.inducedMeasure (F v)))
      (-(∫ p, rescaledGaussian (F s p) *
        (H s p - ⟪F s p,A.normal (PaperRescaling.materialTime T s,p)⟫_ℝ)^2
        ∂(C.inducedMeasure (F s)))) s :=
  A.rescaledArea_derivative_of_ordinary hU T s ht

assert_no_sorry LeanGeometry.Huisken1990.SmoothHypersurfaceFlow.gaussianArea_derivative
assert_no_sorry LeanGeometry.Huisken1990.SmoothHypersurfaceFlow.rescaledArea_derivative
assert_no_sorry LeanGeometry.Huisken1990.SmoothHypersurfaceFlow.rescaledArea_derivative_of_ordinary
assert_no_sorry LeanGeometry.Huisken1990.SmoothHypersurfaceFlow.toCompactFlowAtlas
assert_no_sorry LeanGeometry.Huisken1990.SmoothHypersurfaceFlow.closedFirstVariation
assert_no_sorry LeanGeometry.Huisken1990.SmoothHypersurfaceFlow.areaRatio_derivative
assert_no_sorry LeanGeometry.Huisken1990.MaterialCoordinates.inducedMeasure_eq_withDensity
assert_no_sorry LeanGeometry.Huisken1990.MaterialCoordinates.surfaceIntegrationAtlas
assert_no_sorry LeanGeometry.Huisken1990.SmoothHypersurfaceFlow.rescaled_immersion
assert_no_sorry LeanGeometry.Huisken1990.SmoothHypersurfaceFlow.rescaled_normal_and_trace
assert_no_sorry LeanGeometry.Huisken1990.SmoothHypersurfaceFlow.rescaled_chart_geometry_and_velocity

end HuiskenMonotonicityTests

namespace GaussianDensityTests
open LeanGeometry.Huisken1990 MeasureTheory Set Filter
open scoped Manifold Topology

variable {n : ℕ} {P : Type*} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) P]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ P] [CompactSpace P] [T2Space P]
  [MeasurableSpace P] [BorelSpace P] {U : Set ℝ}

-- An arbitrary spatial center and the moving, unshifted induced area.
example (A : SmoothHypersurfaceFlow n P U 0) (hU : IsOpen U)
    (y : EuclideanSpace ℝ (Fin (n + 1))) {a t₀ : ℝ}
    (ha : a < t₀) (hI : Ioo a t₀ ⊆ U) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto
      (fun t ↦ ∫ p, backwardGaussian n t₀ (A.position (t,p) - y) t ∂(A.inducedArea t))
      (𝓝[<] t₀) (𝓝 L) := by
  change ∃ L : ℝ, 0 ≤ L ∧ Tendsto (A.gaussianAreaAt y t₀) (𝓝[<] t₀) (𝓝 L)
  exact A.exists_gaussianDensity hU y ha hI

-- The available initial slice is included in the scale monotonicity.
example (A : SmoothHypersurfaceFlow n P U 0) (hU : IsOpen U)
    (y : EuclideanSpace ℝ (Fin (n + 1))) (a t₀ : ℝ) (hI : Ico a t₀ ⊆ U) :
    MonotoneOn (fun r : ℝ ↦ A.gaussianAreaAt y t₀ (t₀-r^2))
      {r : ℝ | 0 < r ∧ a ≤ t₀-r^2} :=
  A.gaussianRatio_monotoneOn hU y a t₀ hI

-- The general immersion may have tangential velocity and no global unit normal.
example (A : LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow n P U)
    (hU : IsOpen U) (y : EuclideanSpace ℝ (Fin (n + 1))) {a t₀ : ℝ}
    (ha : a < t₀) (hI : Ioo a t₀ ⊆ U) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto
      (fun t ↦ ∫ p, backwardGaussian n t₀ (A.position (t,p) - y) t ∂(A.inducedArea t))
      (𝓝[<] t₀) (𝓝 L) :=
  A.exists_gaussianDensity hU y ha hI

example (A : LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow n P U)
    (hU : IsOpen U) (y : EuclideanSpace ℝ (Fin (n + 1))) {a t₀ : ℝ}
    (ha : a < t₀) (hI : Ioo a t₀ ⊆ U) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto
      (fun r : ℝ ↦ ∫ p, backwardGaussian n t₀
        (A.position (t₀-r^2,p) - y) (t₀-r^2) ∂(A.inducedArea (t₀-r^2)))
      (𝓝[>] 0) (𝓝 L) :=
  A.exists_gaussianDensity_radius hU y ha hI

-- The largest available radius uses the actual initial slice, without any
-- flow or extension to the left of the initial time.
example {a t₀ : ℝ} (A : LeanGeometry.GMT.MeanCurvatureFlow.GeneralInitialFlow n P a t₀)
    (y : EuclideanSpace ℝ (Fin (n + 1))) (ha : a < t₀) {r : ℝ}
    (hr : 0 < r) (hrmax : r ≤ Real.sqrt (t₀-a)) :
    (∫ p, backwardGaussian n t₀ (A.position (t₀-r^2,p) - y) (t₀-r^2)
      ∂(A.inducedArea (t₀-r^2))) ≤
      ∫ p, backwardGaussian n t₀ (A.position (a,p) - y) a ∂(A.inducedArea a) :=
  A.gaussianRatio_le_initialArea y ha hr hrmax

assert_no_sorry LeanGeometry.GMT.MeanCurvatureFlow.GeneralInitialFlow.of_contMDiffOn
assert_no_sorry LeanGeometry.GMT.MeanCurvatureFlow.GeneralInitialFlow.gaussianArea_continuousOn
assert_no_sorry LeanGeometry.GMT.MeanCurvatureFlow.GeneralInitialFlow.tendsto_gaussianArea_initial
assert_no_sorry LeanGeometry.GMT.MeanCurvatureFlow.GeneralInitialFlow.gaussianRatio_monotoneOn
assert_no_sorry LeanGeometry.GMT.MeanCurvatureFlow.GeneralInitialFlow.gaussianRatio_le_initialArea
assert_no_sorry LeanGeometry.GMT.MeanCurvatureFlow.GeneralInitialFlow.exists_gaussianDensity
assert_no_sorry LeanGeometry.GMT.MeanCurvatureFlow.GeneralInitialFlow.exists_gaussianDensity_radius

assert_no_sorry LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow.gaussianArea_has_nonpositive_derivative
assert_no_sorry LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow.gaussianAreaAt_nonneg
assert_no_sorry LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow.gaussianAreaAt_antitoneOn
assert_no_sorry LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow.exists_gaussianDensity
assert_no_sorry LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow.gaussianRatio_monotoneOn
assert_no_sorry LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow.exists_gaussianDensity_radius

assert_no_sorry LeanGeometry.Huisken1990.SmoothHypersurfaceFlow.gaussianArea_derivative_centered
assert_no_sorry LeanGeometry.Huisken1990.SmoothHypersurfaceFlow.gaussianAreaAt_nonneg
assert_no_sorry LeanGeometry.Huisken1990.SmoothHypersurfaceFlow.gaussianAreaAt_antitoneOn
assert_no_sorry LeanGeometry.Huisken1990.SmoothHypersurfaceFlow.exists_gaussianDensity
assert_no_sorry LeanGeometry.Huisken1990.SmoothHypersurfaceFlow.radius_limit_iff
assert_no_sorry LeanGeometry.Huisken1990.SmoothHypersurfaceFlow.gaussianRatio_monotoneOn
assert_no_sorry LeanGeometry.Huisken1990.SmoothHypersurfaceFlow.exists_gaussianDensity_radius
assert_no_sorry LeanGeometry.Huisken1990.HasClosedFirstVariation.translate

end GaussianDensityTests

section ParametrizedArea

open MeasureTheory
open scoped ENNReal

-- Compactness supplies the finite area input for the parametrized varifold.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (f : EuclideanSpace ℝ (Fin 2) → E)
    (hf : ContDiff ℝ 1 f) (K : Set (EuclideanSpace ℝ (Fin 2))) (hK : IsCompact K)
    (P : OpenGA.Varifold.SurfaceTangentLift f) :
    (OpenGA.Varifold.ofParametrization f hf K P
      (OpenGA.Varifold.finite_area_of_isCompact hf hK)).mass < (⊤ : ℝ≥0∞) := by
  rw [OpenGA.Varifold.mass_ofParametrization]
  exact OpenGA.Varifold.finite_area_of_isCompact hf hK

assert_no_sorry OpenGA.Varifold.mass_ofParametrization
assert_no_sorry OpenGA.Varifold.finite_area_of_isCompact

end ParametrizedArea

section InducedMetricAndEnergy

open Bundle
open scoped ContDiff Manifold

-- The squared length in the induced metric is the squared ambient speed.
example {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {n : ℕ∞ω} (f : M → F) (hf : ContMDiff I 𝓘(ℝ, F) (n + 1) f)
    (hinj : ∀ x, Function.Injective (mvfderiv I f x)) (x : M) (v : TangentSpace I x) :
    (TauCeti.inducedRiemannianMetric f hf hinj).inner x v v = ‖mvfderiv I f x v‖ ^ 2 := by
  rw [TauCeti.inducedRiemannianMetric_inner, real_inner_self_eq_norm_sq]

-- Compute the energy derivative of a fixed-endpoint variation at its central curve.
example {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] {a b : ℝ}
    {F : ℝ → ℝ → M} (hF : TauCeti.Manifold.IsFixedEndpointVariation I 2 F a b) :
    deriv (fun s ↦ TauCeti.Manifold.energy I (F s) a b) 0 =
      -(∫ t in a..b, inner ℝ (TauCeti.Manifold.variationField I F t)
        (CovariantDerivative.acceleration (CovariantDerivative.leviCivitaConnection I M) (F 0) t)) :=
  (TauCeti.Manifold.IsFixedEndpointVariation.hasDerivAt_energy hF).deriv

assert_no_sorry TauCeti.inducedRiemannianMetric_inner
assert_no_sorry TauCeti.Manifold.IsFixedEndpointVariation.hasDerivAt_energy
assert_no_sorry real_inner_self_eq_norm_sq
assert_no_sorry HasDerivAt.deriv

end InducedMetricAndEnergy

section Volume

open MeasureTheory
open scoped ENNReal Pointwise

-- Volume growth of the Minkowski sum of a nonempty compact set with itself.
example {d : ℕ} (hd : 0 < d) (A : Set (PDE.Vec d)) (hA : IsCompact A) (hne : A.Nonempty) :
    2 * volume A ^ ((1 : ℝ) / d) ≤ volume (A + A) ^ ((1 : ℝ) / d) := by
  rw [two_mul]
  exact PDE.brunn_minkowski d hd A A hA hA hne hne

assert_no_sorry PDE.brunn_minkowski

end Volume

section GaussianPoincareEstimate

open MeasureTheory PDE PDE.GaussianPoincare

-- A zero Gaussian mean turns the variance estimate into an L² energy estimate.
example {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) (u : Vec d → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hc : HasCompactSupport u)
    (hmean : (∫ x, u x * heat d t x) = 0) :
    (∫ x, u x ^ 2 * heat d t x) ≤
      2 * t * ∫ x, vecEuclideanNorm (classicalGradient u x) ^ 2 * heat d t x := by
  have h : (∫ x, u x ^ 2 * heat d t x) - (∫ x, u x * heat d t x) ^ 2 ≤
      2 * t * ∫ x, vecEuclideanNorm (classicalGradient u x) ^ 2 * heat d t x :=
    gaussian_poincare_full d hd t ht u hu hc
  simpa only [hmean, zero_pow (by decide : 2 ≠ 0), sub_zero] using h

assert_no_sorry PDE.GaussianPoincare.gaussian_poincare_full

end GaussianPoincareEstimate

section IlmanenCorrectedLocalCurvatureEstimate

open LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology

open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ

local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {y : E} {R : ℝ} (S : RelativeImmersedSurfaceSlice M E y R)

example (hR : 1 < R) :
    (ConnectedComponents.mk '' (S.position ⁻¹' Metric.ball y 1)).Finite :=
  LeanGeometry.Ilmanen1995.RelativeImmersedSurfaceSlice.finite_components_meeting_innerBall S hR

example [IsManifold IP 2 M]
    {D ε : ℝ} {G : ℕ} (hR : 1 < R) (hD : 0 ≤ D) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hImmersionSmooth : ContMDiff IP 𝓘(ℝ, E) 2 S.position)
    (hGenus : materialTwiceCappedGenus 2 (univ : Set M) ≤ (G : ℕ∞))
    (hArea : ∀ s : ℝ, 0 < s → s ≤ R → S.area (S.position ⁻¹' Metric.ball y s) ≤
      ENNReal.ofReal (Real.pi * D * s ^ 2))
    (hH : IntegrableOn (fun x ↦ ‖S.meanCurvature x‖ ^ 2) (S.position ⁻¹' Metric.ball y R) S.area) :
    (1 - ε) * (∫ x in S.position ⁻¹' Metric.ball y 1, S.secondFundamentalSq x ∂S.area) ≤
      (∫ x in S.position ⁻¹' Metric.ball y R, ‖S.meanCurvature x‖ ^ 2 ∂S.area) +
      8 * Real.pi * ((G : ℝ) / 2) -
      8 * Real.pi * (ConnectedComponents.mk '' (S.position ⁻¹' Metric.ball y 1)).ncard +
      24 * Real.pi * D * R ^ 2 / (ε * (R - 1) ^ 2) :=
  LeanGeometry.Ilmanen1995.RelativeImmersedSurfaceSlice.correctedLocalCurvatureEstimate S hR hD hε hε₁ hImmersionSmooth hGenus hArea hH

example [IsManifold IP 2 M]
    {ε : ℝ} (hR : 1 < R) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hImmersionSmooth : ContMDiff IP 𝓘(ℝ, E) 2 S.position) :
    (let B := S.position ⁻¹' Metric.ball y 1
    let B' := S.position ⁻¹' Metric.ball y R
    ENNReal.ofReal (1 - ε) * (∫⁻ x in B, ENNReal.ofReal (S.secondFundamentalSq x) ∂S.area) +
      ENNReal.ofReal (8 * Real.pi * (ConnectedComponents.mk '' B).ncard) ≤
      (∫⁻ x in B', ENNReal.ofReal (‖S.meanCurvature x‖ ^ 2) ∂S.area) +
      ENNReal.ofReal (4 * Real.pi) * ENat.toENNReal (materialTwiceCappedGenus 2 (univ : Set M)) +
      ENNReal.ofReal (24 * Real.pi * R ^ 2 / (ε * (R - 1) ^ 2)) * S.radialAreaRatio) :=
  LeanGeometry.Ilmanen1995.RelativeImmersedSurfaceSlice.correctedLocalCurvatureEstimate_extended S hR hε hε₁ hImmersionSmooth

end IlmanenCorrectedLocalCurvatureEstimate

assert_no_sorry LeanGeometry.Ilmanen1995.RelativeImmersedSurfaceSlice.finite_components_meeting_innerBall
assert_no_sorry LeanGeometry.Ilmanen1995.RelativeImmersedSurfaceSlice.correctedLocalCurvatureEstimate
assert_no_sorry LeanGeometry.Ilmanen1995.RelativeImmersedSurfaceSlice.correctedLocalCurvatureEstimate_extended

assert_no_sorry LeanGeometry.Ilmanen1995.materialImmersionMeanCurvature
assert_no_sorry LeanGeometry.Ilmanen1995.materialImmersionSecondFundamentalSq
assert_no_sorry LeanGeometry.Ilmanen1995.materialImmersionAreaRatio
assert_no_sorry LeanGeometry.Ilmanen1995.existsUnique_materialImmersionArea
assert_no_sorry LeanGeometry.Ilmanen1995.materialImmersionArea
assert_no_sorry LeanGeometry.Ilmanen1995.materialImmersionArea_spec
assert_no_sorry LeanGeometry.Ilmanen1995.correctedLocalCurvatureEstimate_of_smoothImmersion

assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakAreaBlowupAt.exists_radon_weakStaticSurfaceShrinker
assert_no_sorry LeanGeometry.Ilmanen1995.exists_concentrating_slices_with_projection_covers_of_convergent_zoom
assert_no_sorry LeanGeometry.Ilmanen1995.integral_curvature_of_smooth_proper_flow
assert_no_sorry LeanGeometry.Ilmanen1995.integral_curvature_of_compact_flow
assert_no_sorry LeanGeometry.Ilmanen1995.isProperMap_closed_flow_window_of_annular_meanCurvature
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.annular_curvatureEstimate
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.annular_curvatureEstimate_radius
assert_no_sorry LeanGeometry.Ilmanen1995.exists_integral_curvature_cylinder_of_spacetime_proper_mcf
assert_no_sorry LeanGeometry.Ilmanen1995.smoothFlowArea
assert_no_sorry LeanGeometry.Ilmanen1995.smoothFlowArea_spec
assert_no_sorry LeanGeometry.Ilmanen1995.smoothFlowBallEnergy
assert_no_sorry LeanGeometry.Ilmanen1995.exists_nativeFlowCharts
assert_no_sorry LeanGeometry.Ilmanen1995.contMDiff_nativeFlowSlice
assert_no_sorry LeanGeometry.Ilmanen1995.exists_quadratic_concentration_of_smooth_low_defect_slices
assert_no_sorry LeanGeometry.Ilmanen1995.exists_weakShrinker_quadratic_concentration_of_smooth_low_defect_slices
assert_no_sorry LeanGeometry.Ilmanen1995.HasSelectedGaussProjectionCovers
assert_no_sorry LeanGeometry.Ilmanen1995.exists_gauss_patch_projection_covers_on_selected_smallCurvature_slices
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.curvatureEnergyMeasure_ball_le_unit_defect_add_quadratic
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.curvatureEnergyMeasure_ball_le_radial_defect_add_quadratic
assert_no_sorry LeanGeometry.Ilmanen1995.sheetSide
assert_no_sorry LeanGeometry.Ilmanen1995.exists_empty_sheetSide_inter_of_disjoint_frontiers
assert_no_sorry LeanGeometry.Ilmanen1995.sheetSide_subset_of_null_inter
assert_no_sorry LeanGeometry.Ilmanen1995.exists_null_sheetSide_inter_of_embedded_disk_limits
assert_no_sorry LeanGeometry.Ilmanen1995.isLocalExtr_of_null_sheetSide_inter
assert_no_sorry LeanGeometry.Ilmanen1995.tangent_eq_of_embedded_disk_limits
assert_no_sorry LeanGeometry.Ilmanen1995.surfaceVarifoldFirstVariation_eq_half_drift_of_punctured
assert_no_sorry LeanGeometry.Ilmanen1995.surfaceVarifoldFirstVariation_eq_half_drift_of_dominated_sheet
assert_no_sorry LeanGeometry.Ilmanen1995.isWeakStaticSurfaceShrinker_of_punctured

assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.HasProjectionGraphs
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.projectionDiskGraphs_of_cover
assert_no_sorry LeanGeometry.Ilmanen1995.HasSelectedGaussProjectionDiskGraphs
assert_no_sorry LeanGeometry.Ilmanen1995.exists_gauss_patch_projection_disk_graphs_on_selected_smallCurvature_slices
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.mark_gradient_eq_zero
assert_no_sorry LeanGeometry.Ilmanen1995.IsStationarySurfaceVarifold.mark_gradient_eq_zero
assert_no_sorry LeanGeometry.Ilmanen1995.IsStationarySurfaceVarifold.mark_eq_of_support_subset_affinePlane
assert_no_sorry LeanGeometry.Ilmanen1995.IsStationarySurfaceVarifold.eq_map_of_support_subset_affinePlane
assert_no_sorry LeanGeometry.Ilmanen1995.isOpen_inter_lowerSheetPhase
assert_no_sorry LeanGeometry.Ilmanen1995.inter_frontier_lowerSheetPhase
assert_no_sorry LeanGeometry.Ilmanen1995.inter_interior_closure_lowerSheetPhase
assert_no_sorry LeanGeometry.Ilmanen1995.ae_ne_sheet_height
assert_no_sorry LeanGeometry.Ilmanen1995.tendsto_lowerSheetPhase_volume
assert_no_sorry LeanGeometry.Ilmanen1995.tangent_eq_of_embedded_graph_limits
assert_no_sorry LeanGeometry.Ilmanen1995.IsClassicalShrinkerGraphOn
assert_no_sorry LeanGeometry.Ilmanen1995.isClassicalShrinkerGraphOn_iff
assert_no_sorry LeanGeometry.Ilmanen1995.eqOn_of_ordered_classicalShrinkerGraphs
assert_no_sorry LeanGeometry.Ilmanen1995.ordered_of_ae_limits_disjoint_graphs
assert_no_sorry LeanGeometry.Ilmanen1995.eqOn_of_ae_embedded_shrinker_graph_limits
assert_no_sorry LeanGeometry.Ilmanen1995.eqOn_of_embedded_shrinker_graph_limits
assert_no_sorry LeanGeometry.Ilmanen1995.HasSelectedGaussProjectionCovers.diskGraphs
assert_no_sorry LeanGeometry.Ilmanen1995.sheetFootprint
assert_no_sorry LeanGeometry.Ilmanen1995.lowerSheetPhase
assert_no_sorry LeanGeometry.Ilmanen1995.sheetGraphParam
assert_no_sorry LeanGeometry.Ilmanen1995.particle_gaussian_dissipation
assert_no_sorry LeanGeometry.Ilmanen1995.chart_particle_gaussian_dissipation
assert_no_sorry LeanGeometry.Ilmanen1995.material_particle_gaussian_dissipation
assert_no_sorry LeanGeometry.Ilmanen1995.lintegral_backwardGaussian_zero_le_of_area_ratio
assert_no_sorry LeanGeometry.Ilmanen1995.lintegral_ball_velocity_sq_lt_top_of_particle_gaussian
assert_no_sorry LeanGeometry.Ilmanen1995.meanCurvature_dissipation_of_initial_area_ratio
assert_no_sorry LeanGeometry.Ilmanen1995.smoothFlowArea_eq_lintegral_fiber_card
assert_no_sorry LeanGeometry.Ilmanen1995.gaussian_mass_and_dissipation_of_slicewise_proper_flow
assert_no_sorry LeanGeometry.Ilmanen1995.area_and_meanCurvature_of_slicewise_proper_flow
assert_no_sorry LeanGeometry.Ilmanen1995.integral_curvature_of_slicewise_proper_flow

assert_no_sorry LeanGeometry.Ilmanen1995.HasStrongSurfaceTangent
assert_no_sorry LeanGeometry.Ilmanen1995.ae_strongSurfaceTangent_of_vague_unit_defect
assert_no_sorry LeanGeometry.Ilmanen1995.HasStrongSurfaceTangent.projection_eq_of_vague_rescale
assert_no_sorry LeanGeometry.Ilmanen1995.HasStrongSurfaceTangent.unique_of_weakStaticShrinker
assert_no_sorry LeanGeometry.Ilmanen1995.exists_measurable_strongTangent_of_vague_unit_defect
assert_no_sorry LeanGeometry.Ilmanen1995.exists_countable_projection_patches_of_strong_tangent
assert_no_sorry LeanGeometry.Ilmanen1995.isCountablySurfaceRectifiable_of_strong_tangent
assert_no_sorry LeanGeometry.Ilmanen1995.IsStationarySurfaceVarifold.mass_eq_plane_of_support_subset
assert_no_sorry LeanGeometry.Ilmanen1995.SurfacePlane.area
assert_no_sorry LeanGeometry.Ilmanen1995.SurfacePlane.area_ball
assert_no_sorry LeanGeometry.Ilmanen1995.HasStrongSurfaceTangent.vague_tendsto_plane_of_weakStaticShrinker
assert_no_sorry LeanGeometry.Ilmanen1995.SurfacePlane.isFiniteMeasureOnCompacts_area
assert_no_sorry LeanGeometry.Ilmanen1995.HasStrongSurfaceTangent.vague_tendsto_area_of_weakStaticShrinker
assert_no_sorry LeanGeometry.Ilmanen1995.support_area_of_vague_unit_defect
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.mass_absolutelyContinuous_area
assert_no_sorry LeanGeometry.Ilmanen1995.ae_unit_area_density_of_strong_tangent
assert_no_sorry LeanGeometry.Ilmanen1995.HasSurfaceTangentGraph
assert_no_sorry LeanGeometry.Ilmanen1995.exists_surfaceTangentGraph_of_vague_unit_defect
assert_no_sorry LeanGeometry.Ilmanen1995.HasSurfaceTangentGraph.exists_dilated_tangent_field
assert_no_sorry LeanGeometry.Ilmanen1995.HasRectifiableShrinkerEvolution
assert_no_sorry LeanGeometry.Ilmanen1995.HasSurfaceTangentGraph.exists_rectifiableShrinkerEvolution
assert_no_sorry LeanGeometry.Ilmanen1995.HasRectifiableShrinkerEvolution.intervalIntegral_mass
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakAreaBlowupAt.exists_rectifiable_weakStaticSurfaceShrinker

-- Integer weights and all spatial tangents of a prescribed blowup.
assert_no_sorry LeanGeometry.Ilmanen1995.integral_sub_abs_le_of_continuous_compact_control
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.lintegral_projected_fiber_card_bounds
assert_no_sorry LeanGeometry.Ilmanen1995.parabolicSurfaceVarifoldRescale_dilated
assert_no_sorry LeanGeometry.Ilmanen1995.integral_disk_oscillation_le
assert_no_sorry LeanGeometry.Ilmanen1995.exists_nat_of_disk_oscillation
assert_no_sorry LeanGeometry.Ilmanen1995.lintegral_weighted_fiber_le_of_card
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.lintegral_weighted_projected_fiber_le_area
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.volume_le_area_of_subset_projection
assert_no_sorry LeanGeometry.Ilmanen1995.le_norm_projection_of_close
assert_no_sorry LeanGeometry.Ilmanen1995.sq_le_tangentProjectionJacobian_of_close
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.injective_position_fderiv
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.area_le_projected_fiber_card_of_close
assert_no_sorry LeanGeometry.Ilmanen1995.contDiff_weighted_fiber_sum_of_compact
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.exists_projection_branch_with_curvature_control
assert_no_sorry LeanGeometry.Ilmanen1995.IsProjectionCutoff
assert_no_sorry LeanGeometry.Ilmanen1995.exists_projection_cutoff
assert_no_sorry LeanGeometry.Ilmanen1995.projectionTransition
assert_no_sorry LeanGeometry.Ilmanen1995.projectionUnitCore
assert_no_sorry LeanGeometry.Ilmanen1995.projectionUnitCylinder
assert_no_sorry LeanGeometry.Ilmanen1995.isCompact_projectionTransition
assert_no_sorry LeanGeometry.Ilmanen1995.isOpen_projectionUnitCore
assert_no_sorry LeanGeometry.Ilmanen1995.isCompact_projectionUnitCylinder
assert_no_sorry LeanGeometry.Ilmanen1995.SurfacePlane.area_closedBall
assert_no_sorry LeanGeometry.Ilmanen1995.SurfacePlane.projection_calibration
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.projectionPiece
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.isCompact_projectionPiece
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.weightedProjectionCount
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.weightedProjectionCount_gradient
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.varifold_apply
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.volume_noninteger_weightedProjectionCount_le
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.volume_nonzero_weightedProjectionCount_le
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.weightedProjectionCount_setIntegral_le
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.weightedProjectionCount_area_bounds
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.integral_curvature_on_piece_le
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.integral_gradient_weightedProjectionCount_le_transition
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.integral_gradient_weightedProjectionCount_le
assert_no_sorry LeanGeometry.Ilmanen1995.tendsto_setIntegral_of_disk_oscillation
assert_no_sorry LeanGeometry.Ilmanen1995.map_restrict_eq_of_disk_oscillation
assert_no_sorry LeanGeometry.Ilmanen1995.VagueMeasureTendsto.eventually_lt_measure_open
assert_no_sorry LeanGeometry.Ilmanen1995.exists_nat_of_calibrated_projection
assert_no_sorry LeanGeometry.Ilmanen1995.exists_nat_of_vague_flat_limit_of_bounded_curvature
assert_no_sorry LeanGeometry.Ilmanen1995.VagueMeasureTendsto.parabolicSurfaceVarifoldRescale
assert_no_sorry LeanGeometry.Ilmanen1995.exists_immersed_family_of_vague_tangent
assert_no_sorry LeanGeometry.Ilmanen1995.exists_nat_of_flat_tangent_of_vague_curvature
assert_no_sorry LeanGeometry.Ilmanen1995.HasSurfaceTangentGraph.isIntegralSurfaceVarifold
assert_no_sorry LeanGeometry.Ilmanen1995.HasSurfaceTangentGraph.integral_of_vague_curvature
assert_no_sorry LeanGeometry.Ilmanen1995.dilateAreaMeasure_restrict_area
assert_no_sorry LeanGeometry.Ilmanen1995.IsCountablySurfaceRectifiable.image_smul
assert_no_sorry LeanGeometry.Ilmanen1995.HasApproximateSurfaceTangent.dilateAreaMeasure
assert_no_sorry LeanGeometry.Ilmanen1995.IsIntegralSurfaceVarifold.weakShrinkerDilatedVarifold
assert_no_sorry LeanGeometry.Ilmanen1995.eventually_lt_volume_disk_nonzero
assert_no_sorry LeanGeometry.Ilmanen1995.tendsto_integral_curvature_of_concentration
assert_no_sorry LeanGeometry.Ilmanen1995.tendsto_gradient_of_radial_concentration
assert_no_sorry LeanGeometry.Ilmanen1995.pi_le_projectionUnitCylinder_of_radial_concentration
assert_no_sorry LeanGeometry.Ilmanen1995.finite_marks_of_radial_concentration
assert_no_sorry LeanGeometry.Ilmanen1995.SurfacePlane.markedArea
assert_no_sorry LeanGeometry.Ilmanen1995.SurfacePlane.markedBall
assert_no_sorry LeanGeometry.Ilmanen1995.SurfacePlane.isCompact_markedBall
assert_no_sorry LeanGeometry.Ilmanen1995.SurfacePlane.markedArea_markedBall
assert_no_sorry LeanGeometry.Ilmanen1995.SurfacePlane.restrict_markedBall_eq_of_map_projection
assert_no_sorry LeanGeometry.Ilmanen1995.exists_nat_restrict_markedBall_of_finite_marks
assert_no_sorry LeanGeometry.Ilmanen1995.parabolicSurfaceVarifoldRescale_zero_comp
assert_no_sorry LeanGeometry.Ilmanen1995.SurfacePlane.parabolicSurfaceVarifoldRescale_markedArea
assert_no_sorry LeanGeometry.Ilmanen1995.SurfacePlane.restrict_markedBall_of_rescale
assert_no_sorry LeanGeometry.Ilmanen1995.ae_parabolicSurfaceVarifoldRescale_zero_iff
assert_no_sorry LeanGeometry.Ilmanen1995.radial_parabolicSurfaceVarifoldRescale_zero
assert_no_sorry LeanGeometry.Ilmanen1995.rescaled_spatial_tangent
assert_no_sorry LeanGeometry.Ilmanen1995.finite_marks_of_radial_tangent
assert_no_sorry LeanGeometry.Ilmanen1995.exists_nat_markedBall_of_radial_tangent
assert_no_sorry LeanGeometry.Ilmanen1995.SurfacePlane.exists_nat_markedArea_of_markedBalls
assert_no_sorry LeanGeometry.Ilmanen1995.eq_sum_markedArea_of_markedBalls
assert_no_sorry LeanGeometry.Ilmanen1995.IsIntegralPlaneSum
assert_no_sorry LeanGeometry.Ilmanen1995.isIntegralPlaneSum_of_vague_spatial_tangent
assert_no_sorry LeanGeometry.Ilmanen1995.HasIntegralPlaneTangents
assert_no_sorry LeanGeometry.Ilmanen1995.HasSurfaceTangentGraph.hasIntegralPlaneTangents
assert_no_sorry LeanGeometry.Ilmanen1995.HasIntegralPlaneTangents.dilated
assert_no_sorry LeanGeometry.Ilmanen1995.TendstoLocallyHausdorff
assert_no_sorry LeanGeometry.Ilmanen1995.VagueMeasureTendsto.tendstoLocallyHausdorff
assert_no_sorry LeanGeometry.Ilmanen1995.mem_support_of_vague_unit_defect
assert_no_sorry LeanGeometry.Ilmanen1995.tendstoLocallyHausdorff_of_vague_unit_defect
assert_no_sorry LeanGeometry.Ilmanen1995.VagueMeasureTendsto.map_near_one
assert_no_sorry LeanGeometry.Ilmanen1995.VagueMeasureTendsto.smul_near_one
assert_no_sorry LeanGeometry.Ilmanen1995.limits_of_vague_unit_defect_near_one
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.parabolicZoom_inv_zero
assert_no_sorry LeanGeometry.Ilmanen1995.tendsto_defectLIntegral_of_unit_zooms
assert_no_sorry LeanGeometry.Ilmanen1995.support_curvature_subset_of_localHausdorff
assert_no_sorry LeanGeometry.Ilmanen1995.HasCurvatureConcentrationSet
assert_no_sorry LeanGeometry.Ilmanen1995.exists_curvatureConcentrationSet_of_localHausdorff
assert_no_sorry LeanGeometry.Ilmanen1995.HasCurvatureConcentrationSet.ncard_ball
assert_no_sorry LeanGeometry.Ilmanen1995.HasConvergingMaterialSlices
assert_no_sorry LeanGeometry.Ilmanen1995.exists_convergingMaterialSlices_of_normalized
assert_no_sorry LeanGeometry.Ilmanen1995.HasConvergingMaterialSlices.exists_concentration_and_covers
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.corrected_ratio_mono
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.density_le_corrected_ratio
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.upperSemicontinuous_density
assert_no_sorry LeanGeometry.Ilmanen1995.HasIntegralPlaneTangents.eventually_le
assert_no_sorry LeanGeometry.Ilmanen1995.HasIntegralPlaneTangents.eventually_one
assert_no_sorry LeanGeometry.Ilmanen1995.HasIntegralPlaneTangents.exists_locally_constant_density
assert_no_sorry LeanGeometry.Ilmanen1995.SurfacePlane.area_ball_of_mem
assert_no_sorry LeanGeometry.Ilmanen1995.surfaceVarifoldMass_sum_markedArea
assert_no_sorry LeanGeometry.Ilmanen1995.support_sum_plane_area
assert_no_sorry LeanGeometry.Ilmanen1995.eventually_ball_sum_plane_area
assert_no_sorry LeanGeometry.Ilmanen1995.IsIntegralPlaneSum.eq_markedArea_of_lower_bound
assert_no_sorry LeanGeometry.Ilmanen1995.mem_support_parabolicAreaRescale_iff
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.lower_bound_at_moving_centers
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.tendstoLocallyHausdorff_spatial
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.lower_bound_on_spatial_limit
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.planes_of_spatial_limit
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.flat_spatial_limit_of_local_min
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.eventually_flat_of_local_min
assert_no_sorry LeanGeometry.Ilmanen1995.exists_integral_tangent_graph_of_vague_unit_defect
assert_no_sorry LeanGeometry.Ilmanen1995.exists_integral_slices_of_convergent_zoom
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakAreaBlowupAt.exists_integral_weakStaticSurfaceShrinker

-- Integral blowups and the weighted selection from a slicewise proper flow.
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.gaussianDefectLIntegral
assert_no_sorry LeanGeometry.Ilmanen1995.gaussian_window_of_slicewise_proper_flow
assert_no_sorry LeanGeometry.Ilmanen1995.gaussian_defect_of_slicewise_proper_flow
assert_no_sorry LeanGeometry.Ilmanen1995.normalized_mass_oscillation_of_slicewise_proper_flow
assert_no_sorry LeanGeometry.Ilmanen1995.centered_area_rescale_of_slicewise_proper_flow
assert_no_sorry LeanGeometry.Ilmanen1995.normalized_area_moving_of_slicewise_proper_flow
assert_no_sorry LeanGeometry.Ilmanen1995.weak_area_blowup_of_reference_limit_of_slicewise_proper_flow
assert_no_sorry LeanGeometry.Ilmanen1995.exists_weak_area_blowup_of_slicewise_proper_flow
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.tangentPlane_val_eq_native
assert_no_sorry LeanGeometry.Ilmanen1995.measurable_gaussianDefectLIntegral_of_native_slices
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.gaussianDefectLIntegral_parabolicZoom
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.defectLIntegral_le_gaussian
assert_no_sorry LeanGeometry.Ilmanen1995.tendsto_defectLIntegral_of_gaussian
assert_no_sorry LeanGeometry.Ilmanen1995.exists_gaussian_low_defect_slices_of_slicewise_proper_flow
assert_no_sorry LeanGeometry.Ilmanen1995.exists_integral_limit_of_gaussian_slices
assert_no_sorry LeanGeometry.Ilmanen1995.VagueMeasureTendsto.eventually_closedBall_budget
assert_no_sorry LeanGeometry.Ilmanen1995.HasGaussianBlowupSelection
assert_no_sorry LeanGeometry.Ilmanen1995.HasConvergingMaterialSlices.exists_gaussianBlowupSelection
assert_no_sorry LeanGeometry.Ilmanen1995.surfaceGaussianMass
assert_no_sorry LeanGeometry.Ilmanen1995.integrable_surfaceGaussian_of_area_ratio
assert_no_sorry LeanGeometry.Ilmanen1995.VagueMeasureTendsto.tendsto_surfaceGaussianMass
assert_no_sorry LeanGeometry.Ilmanen1995.surfaceGaussianMass_map
assert_no_sorry LeanGeometry.Ilmanen1995.surfaceGaussianMass_parabolicAreaRescale
assert_no_sorry LeanGeometry.Ilmanen1995.surfaceGaussianMass_of_slicewise_proper_flow
assert_no_sorry LeanGeometry.Ilmanen1995.exists_gaussian_density_of_slicewise_proper_flow
assert_no_sorry LeanGeometry.Ilmanen1995.tendsto_surfaceGaussianMass_pole
assert_no_sorry LeanGeometry.Ilmanen1995.all_center_growth_of_slicewise_proper_flow
assert_no_sorry LeanGeometry.Ilmanen1995.HasGaussianBlowupDensity
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakAreaBlowupAt.gaussian_density_of_slicewise_proper_flow
assert_no_sorry LeanGeometry.Ilmanen1995.exists_integral_slices_of_slicewise_reference_limit
assert_no_sorry LeanGeometry.Ilmanen1995.tendsto_surfaceGaussianMass_of_area_density
assert_no_sorry LeanGeometry.Ilmanen1995.HasGaussianBlowupDensity.density_le
assert_no_sorry LeanGeometry.Ilmanen1995.HasRectifiableShrinkerEvolution.measurable_area
assert_no_sorry LeanGeometry.Ilmanen1995.HasRectifiableShrinkerEvolution.selfSimilar
assert_no_sorry LeanGeometry.Ilmanen1995.HasRectifiableShrinkerEvolution.firstVariation_measure
assert_no_sorry LeanGeometry.Ilmanen1995.vague_spatialRescale_restrict_of_mem_nhds
assert_no_sorry LeanGeometry.Ilmanen1995.HasRectifiableShrinkerEvolution.positive_test_domain
assert_no_sorry LeanGeometry.Ilmanen1995.HasRectifiableShrinkerEvolution.brakke_equality
assert_no_sorry LeanGeometry.Ilmanen1995.HasIntegralGaussianBlowup
assert_no_sorry LeanGeometry.Ilmanen1995.exists_integral_slices_of_slicewise_convergent_zoom
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakAreaBlowupAt.exists_integral_slices_of_slicewise_proper_flow
assert_no_sorry LeanGeometry.Ilmanen1995.exists_integral_blowup_of_slicewise_proper_flow

-- Projected weak shrinker graphs and relative minima of the density.
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.eventually_ratio_lt
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.tendsto_ratio_of_local_min
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.tendsto_ball_of_local_min
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.ball_le_of_moving_limit
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.ball_eq_of_moving_limit
assert_no_sorry LeanGeometry.Ilmanen1995.IsStationarySurfaceVarifold.mark_fixes_sub_of_disk_mass
assert_no_sorry LeanGeometry.Ilmanen1995.IsStationarySurfaceVarifold.eq_markedArea_of_uniform_disks
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.stationary_of_moving_limit
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.integrable_stationary_of_moving_limit
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.flat_of_moving_limit
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.exists_moving_plane_subseq
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.uniformly_flat_of_local_min
assert_no_sorry LeanGeometry.Ilmanen1995.surfaceHeightCutoff
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.affine_mean_value
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.eventually_constant_of_local_min
assert_no_sorry LeanGeometry.Ilmanen1995.TendstoLocallyHausdorff.subset_posTangentConeAt
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.exists_plane_le_posTangentConeAt
assert_no_sorry LeanGeometry.Ilmanen1995.IsOrthogonalSurfaceGraph
assert_no_sorry LeanGeometry.Ilmanen1995.IsOrthogonalSurfaceGraph.projection
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.exists_c1_half_graph_of_local_min
assert_no_sorry LeanGeometry.Ilmanen1995.IsProjectedSurfaceChart
assert_no_sorry LeanGeometry.Ilmanen1995.IsProjectedSurfaceChart.regular
assert_no_sorry LeanGeometry.Ilmanen1995.IsProjectedSurfaceChart.strong_tangent
assert_no_sorry LeanGeometry.Ilmanen1995.IsOrthogonalSurfaceGraph.projected_chart
assert_no_sorry LeanGeometry.Ilmanen1995.IsProjectedSurfaceChart.area
assert_no_sorry LeanGeometry.Ilmanen1995.HasSurfaceTangentGraph.restrict_projected_chart
assert_no_sorry LeanGeometry.Ilmanen1995.HasSurfaceTangentGraph.ae_projected_chart
assert_no_sorry LeanGeometry.Ilmanen1995.IsProjectedSurfaceChart.marked
assert_no_sorry LeanGeometry.Ilmanen1995.IsProjectedSurfaceChart.continuous_marked
assert_no_sorry LeanGeometry.Ilmanen1995.HasSurfaceTangentGraph.restrict_marked_chart
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakShrinkerChartOn
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.weak_shrinker_chart
assert_no_sorry LeanGeometry.Ilmanen1995.HasWeakShrinkerGraphAt
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.exists_weak_graph_of_local_min
assert_no_sorry LeanGeometry.Ilmanen1995.HasWeakShrinkerGraphAt.unique_tangent
assert_no_sorry LeanGeometry.Ilmanen1995.HasWeakShrinkerGraphAt.eventually_eq
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.dense_weak_graphs
assert_no_sorry LeanGeometry.Ilmanen1995.HasIntegralGaussianBlowup.dense_weak_graphs
assert_no_sorry LeanGeometry.Ilmanen1995.HasIntegralGaussianBlowup.weak_graphs_of_mass_lt_two

-- Smooth local shrinkers, uniform tangent graph bounds and normal motion.
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakShrinkerChartOn.smooth_of_projected
assert_no_sorry LeanGeometry.Ilmanen1995.HasSmoothShrinkerGraphAt
assert_no_sorry LeanGeometry.Ilmanen1995.HasWeakShrinkerGraphAt.smooth
assert_no_sorry LeanGeometry.Ilmanen1995.HasSmoothShrinkerGraphAt.weak
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.exists_smooth_graph_of_local_min
assert_no_sorry LeanGeometry.Ilmanen1995.HasIntegralGaussianBlowup.dense_smooth_graphs
assert_no_sorry LeanGeometry.Ilmanen1995.HasIntegralGaussianBlowup.smooth_graphs_of_mass_lt_two
assert_no_sorry LeanGeometry.Ilmanen1995.HasTangentGraphBounds
assert_no_sorry LeanGeometry.Ilmanen1995.IsProjectedSurfaceChart.tangent_graph
assert_no_sorry LeanGeometry.Ilmanen1995.HasSmoothShrinkerGraphAt.tangent_graph
assert_no_sorry LeanGeometry.Ilmanen1995.HasIntegralGaussianBlowup.smooth_patch_evolution

-- Component counts, boundary incidence and regular cuts of material approximations.
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.pi_le_two_integral_secondFundamentalSq_of_compact_open
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.euler_le_components_of_regular_ball_of_small_energy
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.HasMaterialCutTopology
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.exists_regular_cut_of_annular_bounds
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.regular_cuts_of_vague_density
assert_no_sorry LeanGeometry.Ilmanen1995.HasIntegralGaussianBlowup.regular_material_cuts

-- Interior mass, local multiplicity and embedded material cuts.
assert_no_sorry LeanGeometry.Ilmanen1995.firstVariation_immersedMaterialSurfaceVarifold_of_compact_preimage
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.tendsto_normalized_mass_on_open
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.firstVariation_on_open
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.mass_ratio_on_open
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.local_multiplicity_bound
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.injOn_of_local_mass_bound
assert_no_sorry LeanGeometry.Ilmanen1995.HasConvergingMaterialSlices.unit_defect
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.uniform_interior_mass_of_defect
assert_no_sorry LeanGeometry.Ilmanen1995.HasIntegralGaussianBlowup.approximation_interior
assert_no_sorry LeanGeometry.Ilmanen1995.HasIntegralGaussianBlowup.embedded_material_cuts

-- Nested cuts and embedded components.
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.RadialCoareaKernel.two_pi_le_integral_majorant_on
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.CoversMaterialComponents
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.IsCoveringMaterialCut
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.covering_cuts_of_vague_density
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.IsCoveringMaterialCut.nested
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.HasNestedMaterialCuts
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.nested_cuts_of_vague_density
assert_no_sorry LeanGeometry.Ilmanen1995.HasIntegralGaussianBlowup.nested_material_cuts
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.materialComponent
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.HasNestedMaterialCuts.component_mass
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.IsEmbeddedMaterialPart
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.HasNestedMaterialCuts.embedded_interior
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.HasNestedMaterialCuts.embedded_components
assert_no_sorry LeanGeometry.Ilmanen1995.HasIntegralGaussianBlowup.embedded_components

-- Unit component limits and exact support counts.
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.partVarifold
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.mass_partVarifold
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.IsComponentLabeling
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.IsComponentLabeling.sum_partVarifold
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.IsComponentLabeling.exists_joint_limit
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinkerOn
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinkerOn.integrable
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.IsComponentLabeling.weak_limit
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.IsComponentLabeling.lower_density
assert_no_sorry LeanGeometry.Ilmanen1995.IsLocalComponentSum
assert_no_sorry LeanGeometry.Ilmanen1995.IsLocalComponentSum.le
assert_no_sorry LeanGeometry.Ilmanen1995.IsLocalComponentSum.support_subset
assert_no_sorry LeanGeometry.Ilmanen1995.IsLocalComponentSum.restrict
assert_no_sorry LeanGeometry.Ilmanen1995.IsLocalComponentSum.mass
assert_no_sorry LeanGeometry.Ilmanen1995.IsLocalComponentSum.count_of_integer_density
assert_no_sorry LeanGeometry.Ilmanen1995.HasLocalUnitComponents
assert_no_sorry LeanGeometry.Ilmanen1995.HasEmbeddedComponentSequence
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.HasNestedMaterialCuts.exists_unit_limits
assert_no_sorry LeanGeometry.Ilmanen1995.HasLocalUnitComponents.area
assert_no_sorry LeanGeometry.Ilmanen1995.HasSurfaceTangentGraph.submeasure_marked
assert_no_sorry LeanGeometry.Ilmanen1995.HasLocalUnitComponents.marked_area
assert_no_sorry LeanGeometry.Ilmanen1995.HasEmbeddedComponentSequence.support_subset
assert_no_sorry LeanGeometry.Ilmanen1995.HasEmbeddedComponentSequence.mass_le
assert_no_sorry LeanGeometry.Ilmanen1995.HasEmbeddedComponentSequence.sum_of_sphere_null
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.mass_partVarifold_of_embedding
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.IsComponentLabeling.image_area
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.IsComponentLabeling.image_limits
assert_no_sorry LeanGeometry.Ilmanen1995.HasLocalUnitComponents.count
assert_no_sorry LeanGeometry.Ilmanen1995.HasIntegralGaussianBlowup.unit_component_limits

-- Local smooth self-shrinker graphs and negative-time evolution on individual component limits.
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinkerOn.radialCutoffMass_deriv_lower
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinkerOn.monotoneOn_radialCutoffMass
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinkerOn.monotoneOn_ball_area_ratio
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinkerOn.corrected_ratio_mono
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinkerOn.density_le_corrected_ratio
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinkerOn.eventually_ratio_lt
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinkerOn.firstVariation_spatialRescale_eq_drift
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinkerOn.abs_firstVariation_spatialRescale_le
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinkerOn.stationary_of_moving_limit
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinkerOn.lower_bound_at_moving_centers
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinkerOn.tendstoLocallyHausdorff_spatial
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinkerOn.lower_bound_on_spatial_limit
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinkerOn.tendsto_ratio_of_constant_density
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinkerOn.ball_le_of_moving_limit
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinkerOn.flat_of_moving_limit
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinkerOn.exists_moving_plane_subseq
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinkerOn.uniformly_flat_of_constant_density
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinkerOn.exists_plane_le_posTangentConeAt
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinkerOn.affine_mean_value
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinkerOn.exists_c1_half_graph_of_constant_density
assert_no_sorry LeanGeometry.Ilmanen1995.HasStrongSurfaceTangent.mono
assert_no_sorry LeanGeometry.Ilmanen1995.IsProjectedSurfaceChart.unique_strong_tangent
assert_no_sorry LeanGeometry.Ilmanen1995.HasSurfaceTangentGraph.ae_submeasure_projected_chart
assert_no_sorry LeanGeometry.Ilmanen1995.HasSurfaceTangentGraph.submeasure_restrict_marked_chart
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinkerOn.weak_shrinker_chart_of_submeasure
assert_no_sorry LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinkerOn.exists_smooth_chart_of_submeasure
assert_no_sorry LeanGeometry.Ilmanen1995.HasUnitSmoothShrinkerGraphAt
assert_no_sorry LeanGeometry.Ilmanen1995.HasUnitSmoothShrinkerGraphAt.tangent_graph
assert_no_sorry LeanGeometry.Ilmanen1995.HasUnitSmoothShrinkerGraphAt.smooth_evolution
assert_no_sorry LeanGeometry.Ilmanen1995.HasLocalUnitComponents.support_inter_ball
assert_no_sorry LeanGeometry.Ilmanen1995.HasLocalUnitComponents.smooth_graph
assert_no_sorry LeanGeometry.Ilmanen1995.HasLocalUnitComponents.smooth_center_graph
assert_no_sorry LeanGeometry.Ilmanen1995.HasLocalUnitComponents.dilated_mass_sum
assert_no_sorry LeanGeometry.Ilmanen1995.HasIntegralGaussianBlowup.unit_component_smooth_graphs

-- Ilmanen (1995), Theorem 4 (unrestricted genus and local cylinder genus).
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.RadialCoareaKernel.ae_regularBall_curvature_upper_bound_local
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.annular_curvatureEstimate_local
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.annular_curvatureEstimate_radius_local
assert_no_sorry LeanGeometry.Ilmanen1995.smoothFlowBallLIntegral
assert_no_sorry LeanGeometry.Ilmanen1995.smoothFlowBallLIntegral_eq_ofReal
assert_no_sorry LeanGeometry.Ilmanen1995.measurable_smoothFlowBallLIntegral_on_Ico
assert_no_sorry LeanGeometry.Ilmanen1995.infinite_twiceCappedGenus_toNat_truncation
assert_no_sorry LeanGeometry.Ilmanen1995.local_integral_curvature_of_slicewise_proper_flow
assert_no_sorry LeanGeometry.Ilmanen1995.unrestricted_cylinder_integral_curvature_of_slicewise_proper_flow
assert_no_sorry LeanGeometry.Ilmanen1995.unrestricted_integral_curvature_of_slicewise_proper_flow
assert_no_sorry LeanGeometry.Ilmanen1995.unrestricted_integral_curvature_of_global_area_ratio

-- Ilmanen (1995), Theorem 1 (branched conformal self-shrinker tangent flows).
assert_no_sorry LeanGeometry.Ilmanen1995.theorem1_blowup_branched_shrinker
assert_no_sorry LeanGeometry.Ilmanen1995.theorem1_slicewise_proper_flow_branched_shrinker

-- Ilmanen (1995), Theorem 2 (global smoothness of embedded tangent flows in dimension 3).
assert_no_sorry LeanGeometry.Ilmanen1995.theorem2_blowup_embedded_shrinker_smooth
assert_no_sorry LeanGeometry.Ilmanen1995.theorem2_slicewise_proper_embedded_tangent_flow_smooth
assert_no_sorry LeanGeometry.Ilmanen1995.theorem2_compact_embedded_tangent_flow_smooth
