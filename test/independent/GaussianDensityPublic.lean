import LeanGeometry

open Set Filter MeasureTheory
open scoped Manifold Topology ContDiff
open LeanGeometry.Huisken1990
open LeanGeometry.GMT.MeanCurvatureFlow

variable {n : ℕ} {P : Type*} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) P]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ P]
  [CompactSpace P] [T2Space P] [MeasurableSpace P] [BorelSpace P]

-- The final time is absent from the domain; the spatial center is arbitrary.
example {a t₀ : ℝ} (ha : a < t₀) (A : GeneralSmoothFlow n P (Ioo a t₀))
    (y : EuclideanSpace ℝ (Fin (n+1))) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto
      (fun t ↦ ∫ p, (4 * Real.pi * (t₀-t)) ^ (-((n : ℝ) / 2)) *
        Real.exp (-‖A.position (t,p) - y‖ ^ 2 / (4 * (t₀-t))) ∂(A.inducedArea t))
      (𝓝[<] t₀) (𝓝 L) := by
  simpa only [backwardGaussian] using
    A.exists_gaussianDensity isOpen_Ioo y ha (Subset.rfl : Ioo a t₀ ⊆ Ioo a t₀)

-- The ratio uses the actual induced area at time t₀-r² and radius r → 0⁺.
example {a t₀ : ℝ} (ha : a < t₀) (A : GeneralSmoothFlow n P (Ioo a t₀))
    (y : EuclideanSpace ℝ (Fin (n+1))) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto
      (fun r : ℝ ↦ ∫ p, (4 * Real.pi * r^2) ^ (-((n : ℝ) / 2)) *
        Real.exp (-‖A.position (t₀-r^2,p) - y‖ ^ 2 / (4 * r^2))
          ∂(A.inducedArea (t₀-r^2))) (𝓝[>] 0) (𝓝 L) := by
  simpa only [backwardGaussian, sub_sub_cancel] using
    A.exists_gaussianDensity_radius isOpen_Ioo y ha (Subset.rfl : Ioo a t₀ ⊆ Ioo a t₀)

-- Gaussian ratios are nondecreasing in every available positive scale.
example {a t₀ : ℝ} (A : GeneralSmoothFlow n P (Iio t₀))
    (y : EuclideanSpace ℝ (Fin (n+1))) :
    MonotoneOn (fun r : ℝ ↦ ∫ p, (4 * Real.pi * r^2) ^ (-((n : ℝ) / 2)) *
      Real.exp (-‖A.position (t₀-r^2,p) - y‖ ^ 2 / (4 * r^2))
        ∂(A.inducedArea (t₀-r^2))) {r : ℝ | 0 < r ∧ a ≤ t₀-r^2} := by
  simpa only [GeneralSmoothFlow.gaussianAreaAt, backwardGaussian, sub_sub_cancel] using
    A.gaussianRatio_monotoneOn isOpen_Iio y a t₀ (fun _ h ↦ h.2)
