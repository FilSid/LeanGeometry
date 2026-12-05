module

import LeanGeometry.Huisken1990.NativeMonotonicity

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

-- Keep old type, projection and ordinary derivative dot notation reachable.
example (A : SmoothHypersurfaceFlow n P U 0) (z : ℝ × P) :
    A.position z = SmoothHypersurfaceFlow.position A z := rfl
