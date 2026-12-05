module

import LeanGeometry.MeanCurvatureFlow.Monotonicity

open LeanGeometry.Huisken1990 MeasureTheory Set
open scoped Manifold InnerProductSpace ContDiff

variable {n : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) P]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ P] [CompactSpace P] [T2Space P]
  [MeasurableSpace P] [BorelSpace P] [Nonempty P] {U : Set ℝ}

-- Use the exact negative-square equality at an arbitrary pole.
example (A : SmoothHypersurfaceFlow n P U 0) (hU : IsOpen U)
    (y : EuclideanSpace ℝ (Fin (n+1))) {T t : ℝ} (ht : t ∈ U) (hlt : t < T) :
    HasDerivAt (fun u ↦ ∫ p, backwardGaussian n T (A.position (u,p) - y) u ∂(A.inducedArea u))
      (-(∫ p, backwardGaussian n T (A.position (t,p) - y) t *
        (A.mean (t,p) - (2 * (T-t))⁻¹ * ⟪A.position (t,p) - y,A.normal (t,p)⟫_ℝ)^2
        ∂(A.inducedArea t))) t :=
  A.gaussianArea_derivative_centered hU y ht hlt
