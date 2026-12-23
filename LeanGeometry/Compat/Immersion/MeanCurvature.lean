module

public import PaperLib.Geometry.MinimalSurface.SubmanifoldMeanCurvature
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-! # Trace and average conventions for the same diagonal second fundamental form

PaperLib uses the trace. Both identities include zero-dimensional sources.
They compare normalizations on one fixed diagonal and metric.
-/

namespace LeanGeometry.Compat

open Bundle Manifold PaperLib.Geometry.MinimalSurface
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

/-- Frame average of the diagonal in PaperLib's trace formula. -/
public noncomputable def averagedImmersionMeanCurvature (f : M → N) (x : M) :
    TangentSpace J (f x) :=
  (Module.finrank ℝ E : ℝ)⁻¹ • ∑ i, immersionSecondFundamentalFormDiag I J f x
    (stdOrthonormalBasis ℝ (TangentSpace I x) i)

/-- Normalize the trace by the source dimension. -/
public theorem averagedImmersionMeanCurvature_eq_inv_smul (f : M → N) (x : M) :
    averagedImmersionMeanCurvature I J f x =
      (Module.finrank ℝ E : ℝ)⁻¹ • immersionMeanCurvature I J f x := by
  rw [averagedImmersionMeanCurvature, immersionMeanCurvature_def]

/-- Recover the trace, including the empty frame in dimension zero. -/
public theorem immersionMeanCurvature_eq_smul_average (f : M → N) (x : M) :
    immersionMeanCurvature I J f x =
      (Module.finrank ℝ E : ℝ) • averagedImmersionMeanCurvature I J f x := by
  rw [averagedImmersionMeanCurvature_eq_inv_smul]
  by_cases h : Module.finrank ℝ E = 0
  · have hempty : IsEmpty (Fin (Module.finrank ℝ (TangentSpace I x))) := by
      rw [TauCeti.finrank_tangentSpace, h]
      infer_instance
    simp [immersionMeanCurvature_def]
  · exact (smul_inv_smul₀ (by exact_mod_cast h : (Module.finrank ℝ E : ℝ) ≠ 0) _).symm

end LeanGeometry.Compat
