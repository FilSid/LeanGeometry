module

import LeanGeometry
import Mathlib.Util.AssertNoSorry
import PaperLib.MeasureTheory.Geometric.ProjectionGrassmannian
import PaperLib.MeasureTheory.Geometric.Varifold
import PaperLib.Geometry.BrakkeFlow.IntegralBrakkeFlow
import PaperLib.Geometry.GeometricFlow.MeanCurvatureFlows
import PaperLib.Geometry.Riemannian.SubmanifoldVariation.FirstVariation
import PaperLib.Geometry.GeometricFlowsMinMax.VarifoldMonotonicity
import PaperLib.Geometry.Riemannian.SecondFundamentalForm

/-! Exercises all seven upstream modules alongside the unqualified LeanGeometry root entry. -/

open Filter Manifold MeasureTheory Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

example (k : ℕ) : IsCompact (projectionGrassmannian E k) :=
  isCompact_projectionGrassmannian

example {k : ℕ} {Ω : Set E} {V : Measure (E × (E →L[ℝ] E))} (hV : IsVarifoldOn k Ω V) :
    varifoldWeight k V = Measure.map Prod.fst V :=
  hV.varifoldWeight_eq_map_fst

example (k : ℕ) (X₀ : E × ℝ) :
    brakkeGaussianDensity k (fun _ ↦ (0 : Measure E)) X₀ = 0 :=
  brakkeGaussianDensity_zero k X₀

example {k : ℕ} {μ : ℝ → Measure E} {X₀ : E × ℝ} {R : ℝ} (hR : 0 < R)
    (hmono : MonotoneOn (brakkeGaussianDensityRatio k μ X₀) (Ioc 0 R)) :
    Tendsto (brakkeGaussianDensityRatio k μ X₀) (𝓝[>] 0) (𝓝 (brakkeGaussianDensity k μ X₀)) :=
  tendsto_brakkeGaussianDensityRatio_of_monotoneOn hR hmono

example {k : ℕ} {I J : Set ℝ} {μ : ℝ → Measure E}
    (hμ : IsIntegralBrakkeFlowOn k I μ) (hJI : J ⊆ I) : IsIntegralBrakkeFlowOn k J μ :=
  hμ.mono hJI

example {k : ℕ} {Ω : Set E} {V : Measure (E × (E →L[ℝ] E))}
    (hV : IsStationaryVarifoldOn k Ω V) {x₀ : E} {R : ℝ}
    (hsub : Metric.closedBall x₀ R ⊆ Ω) :
    MonotoneOn (varifoldVolumeRatio k V x₀) (Ioo 0 R) :=
  hV.monotoneOn_varifoldVolumeRatio hsub

example {k : ℕ} (W : Submodule ℝ E) (hW : finrank ℝ W = k) (x₀ : E) {σ : ℝ} (hσ : 0 < σ) :
    gaussianAreaFunctional k x₀ σ (flatPlaneVarifold k W) =
      Real.exp (-‖(W.starProjection : E →L[ℝ] E).orthCompl x₀‖ ^ 2 / (4 * σ)) :=
  gaussianAreaFunctional_flatPlaneVarifold W hW x₀ hσ

end Euclidean

section SmoothFlow

open PaperLib.CurvatureFlows

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (finrank ℝ E = n + 1)]

example (hn : 1 ≤ n) (R : ℝ) :
    IsSmoothMeanCurvatureFlowOn (𝓡 n) 𝓘(ℝ, E)
      (fun (t : ℝ) (p : Metric.sphere (0 : E) 1) ↦ Real.sqrt (R ^ 2 - 2 * (n : ℝ) * t) • (p : E))
      (Iio (R ^ 2 / (2 * (n : ℝ)))) :=
  isSmoothMeanCurvatureFlowOn_shrinkingSphere hn R

end SmoothFlow

section FirstVariation

open PaperLib.Geometry.Riemannian.SubmanifoldVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

example {X : ℝ → M → F} (t : ℝ)
    (hX : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, F) ∞ (Function.uncurry X))
    (hinj : ∀ τ : ℝ, ∀ x : M, Function.Injective (mvfderiv I (X τ) x)) :
    let hslice : ∀ τ : ℝ, ContMDiff I 𝓘(ℝ, F) ∞ (X τ) := fun _ ↦
      hX.comp (contMDiff_const.prodMk contMDiff_id)
    HasDerivAt (fun τ ↦ inducedTotalVolume I M (X τ) (hslice τ) (hinj τ))
      (-∫ x, inner ℝ (inducedMeanCurvature I (X t) (hslice t) (hinj t) x)
          (variationVelocity X t x)
        ∂inducedVolume I M (X t) (hslice t) (hinj t)) t :=
  hasDerivAt_inducedTotalVolume_univ t hX hinj

end FirstVariation

section SecondFundamentalForm

open Bundle TauCeti.Manifold
open scoped TauCeti

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y)]

example [I_M.Boundaryless] [T2Space M] {φ : M → N} {x : M}
    (hφ : ContMDiffAt I_M I_N 2 φ x) (u v : TangentSpace I_M x) :
    manifoldSecondFundamentalForm I_M I_N φ x u v =
      manifoldSecondFundamentalForm I_M I_N φ x v u :=
  manifoldSecondFundamentalForm_symm hφ u v

end SecondFundamentalForm

assert_no_sorry MeasureTheory.isCompact_projectionGrassmannian
assert_no_sorry MeasureTheory.IsVarifoldOn.varifoldWeight_eq_map_fst
assert_no_sorry MeasureTheory.brakkeGaussianDensity_zero
assert_no_sorry MeasureTheory.tendsto_brakkeGaussianDensityRatio_of_monotoneOn
assert_no_sorry PaperLib.CurvatureFlows.isSmoothMeanCurvatureFlowOn_shrinkingSphere
assert_no_sorry PaperLib.Geometry.Riemannian.SubmanifoldVariation.hasDerivAt_inducedTotalVolume_univ
assert_no_sorry MeasureTheory.IsIntegralBrakkeFlowOn.mono
assert_no_sorry MeasureTheory.IsStationaryVarifoldOn.monotoneOn_varifoldVolumeRatio
assert_no_sorry MeasureTheory.gaussianAreaFunctional_flatPlaneVarifold
assert_no_sorry TauCeti.Manifold.manifoldSecondFundamentalForm_symm

#print axioms MeasureTheory.isCompact_projectionGrassmannian
#print axioms MeasureTheory.IsVarifoldOn.varifoldWeight_eq_map_fst
#print axioms MeasureTheory.brakkeGaussianDensity_zero
#print axioms MeasureTheory.tendsto_brakkeGaussianDensityRatio_of_monotoneOn
#print axioms PaperLib.CurvatureFlows.isSmoothMeanCurvatureFlowOn_shrinkingSphere
#print axioms PaperLib.Geometry.Riemannian.SubmanifoldVariation.hasDerivAt_inducedTotalVolume_univ
#print axioms MeasureTheory.IsIntegralBrakkeFlowOn.mono
#print axioms MeasureTheory.IsStationaryVarifoldOn.monotoneOn_varifoldVolumeRatio
#print axioms MeasureTheory.gaussianAreaFunctional_flatPlaneVarifold
#print axioms TauCeti.Manifold.manifoldSecondFundamentalForm_symm

#print axioms CovariantDerivative.trivial
#print axioms CovariantDerivative.trivial_apply
#print axioms CovariantDerivative.trivial_contMDiff

open Lean in
run_cmd do
  let env ← getEnv
  let upstream := `TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
  for (name, expected) in [
      (`CovariantDerivative.trivial, upstream),
      (`CovariantDerivative.trivial_apply, upstream),
      (`CovariantDerivative.trivial_contMDiff, `LeanGeometry.Imports.Bundles)] do
    let some index := env.getModuleIdxFor? name
      | throwError m!"Missing declaration: {name}"
    let provider := env.header.moduleNames[index.toNat]!
    unless provider == expected do
      throwError m!"Unexpected provider of {name}: {provider} (expected {expected})"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for name in [
      `MeasureTheory.isCompact_projectionGrassmannian,
      `MeasureTheory.IsVarifoldOn.varifoldWeight_eq_map_fst,
      `MeasureTheory.brakkeGaussianDensity_zero,
      `MeasureTheory.tendsto_brakkeGaussianDensityRatio_of_monotoneOn,
      `PaperLib.CurvatureFlows.isSmoothMeanCurvatureFlowOn_shrinkingSphere,
      `PaperLib.Geometry.Riemannian.SubmanifoldVariation.hasDerivAt_inducedTotalVolume_univ,
      `MeasureTheory.IsIntegralBrakkeFlowOn.mono,
      `MeasureTheory.IsStationaryVarifoldOn.monotoneOn_varifoldVolumeRatio,
      `MeasureTheory.gaussianAreaFunctional_flatPlaneVarifold,
      `TauCeti.Manifold.manifoldSecondFundamentalForm_symm,
      `CovariantDerivative.trivial,
      `CovariantDerivative.trivial_apply,
      `CovariantDerivative.trivial_contMDiff] do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"{name} depends on unapproved axiom {axiomName}"
