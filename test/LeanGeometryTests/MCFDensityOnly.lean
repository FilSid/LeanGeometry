module

import LeanGeometry.MeanCurvatureFlow.Density

open Set Filter MeasureTheory
open scoped Manifold Topology ContDiff
open LeanGeometry.Huisken1990
open LeanGeometry.GMT.MeanCurvatureFlow

variable {n : ℕ} {P : Type*} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) P]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ P]
  [CompactSpace P] [T2Space P] [MeasurableSpace P] [BorelSpace P]

-- Construct the half-open flow from interior MCF and actual one-sided smooth
-- spacetime data, then call the endpoint theorem with no extra area premise.
example {a T r : ℝ} (ha : a < T) (A : GeneralSmoothFlow n P (Ioo a T))
    (hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n+1))) ∞ A.position (Ico a T ×ˢ univ))
    (himm : Manifold.IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n+1))) ∞ (fun p ↦ A.position (a,p)))
    (y : EuclideanSpace ℝ (Fin (n+1))) (hr : 0 < r)
    (hrmax : r ≤ Real.sqrt (T-a)) :
    (∫ p, (4 * Real.pi * r^2) ^ (-((n : ℝ) / 2)) *
      Real.exp (-‖A.position (T-r^2,p) - y‖ ^ 2 / (4 * r^2))
      ∂(A.inducedArea (T-r^2))) ≤
    ∫ p, (4 * Real.pi * (T-a)) ^ (-((n : ℝ) / 2)) *
      Real.exp (-‖A.position (a,p) - y‖ ^ 2 / (4 * (T-a))) ∂(A.inducedArea a) := by
  simpa only [backwardGaussian, sub_sub_cancel, GeneralInitialFlow.inducedArea,
    GeneralInitialFlow.of_contMDiffOn] using
    (GeneralInitialFlow.of_contMDiffOn A hsmooth himm).gaussianRatio_le_initialArea y ha hr hrmax
