module

import LeanGeometry.Bridges.Immersion.MeanCurvature
import Mathlib.Util.AssertNoSorry

open Bundle Manifold LeanGeometry.Compat PaperLib.Geometry.MinimalSurface
open scoped Bundle Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] (J : ModelWithCorners ℝ F K)
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

-- The source dimension controls the factor, even in positive codimension.
example (f : M → N) (x : M) :
    averagedImmersionMeanCurvature I J f x =
      (Module.finrank ℝ E : ℝ)⁻¹ • immersionMeanCurvature I J f x :=
  averagedImmersionMeanCurvature_eq_inv_smul I J f x

example (f : M → N) (x : M) :
    immersionMeanCurvature I J f x =
      (Module.finrank ℝ E : ℝ) • averagedImmersionMeanCurvature I J f x :=
  immersionMeanCurvature_eq_smul_average I J f x

example (f : M → N) (x : M) (h : Module.finrank ℝ E = 2) :
    immersionMeanCurvature I J f x = (2 : ℝ) • averagedImmersionMeanCurvature I J f x := by
  simpa only [h, Nat.cast_ofNat] using immersionMeanCurvature_eq_smul_average I J f x

example (f : M → N) (x : M) (h : Module.finrank ℝ E = 0) :
    immersionMeanCurvature I J f x = 0 ∧ averagedImmersionMeanCurvature I J f x = 0 := by
  constructor
  · rw [immersionMeanCurvature_eq_smul_average, h, Nat.cast_zero, zero_smul]
  · rw [averagedImmersionMeanCurvature_eq_inv_smul, h, Nat.cast_zero, inv_zero, zero_smul]

assert_no_sorry LeanGeometry.Compat.averagedImmersionMeanCurvature
assert_no_sorry LeanGeometry.Compat.averagedImmersionMeanCurvature_eq_inv_smul
assert_no_sorry LeanGeometry.Compat.immersionMeanCurvature_eq_smul_average
