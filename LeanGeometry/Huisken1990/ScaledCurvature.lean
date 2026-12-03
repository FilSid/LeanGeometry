module

public import LeanGeometry.Huisken1990.ClassicalFlow
public import LeanGeometry.Huisken1990.PaperRescaling
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! # Geometry of the rescaled classical immersion

For equation (3) of Huisken (1990), p. 287, compute the mean curvature of the
rescaled immersion using any basis of the material tangent space. This relates
the scalar in Corollary 3.2 directly to the normal of the original hypersurface
and to the actual rescaled material velocity in equation (4).
-/

namespace LeanGeometry.Huisken1990

open Function Filter Set Topology
open scoped ContDiff Manifold InnerProductSpace
open PaperRescaling

local notation "V(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "I(" n ")" => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))

variable {n : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace V(n) P] [IsManifold I(n) ∞ P]
  {U : Set ℝ} (A : SmoothHypersurfaceFlow n P U 0)

private theorem rescaled_differential (T s : ℝ) (hU : IsOpen U) (ht : materialTime T s ∈ U)
    (p : P) (v : TangentSpace I(n) p) :
    ambientDifferential (n := n) (position T (fun t q ↦ A.position (t,q)) s) p v =
      scale T s • ambientDifferential (n := n) (fun q ↦ A.position (materialTime T s,q)) p v := by
  let t := materialTime T s
  let F := fun q ↦ A.position (t,q)
  have hd : MDifferentiableAt I(n) I(n+1) F p :=
    ((A.smooth_position.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht,trivial⟩)).comp
      p (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  change ambientDifferential (n := n) (scale T s • F) p v = scale T s • ambientDifferential (n := n) F p v
  unfold ambientDifferential
  rw [const_smul_mfderiv hd (scale T s)]
  rfl

namespace SmoothHypersurfaceFlow

/-- Each slice of the rescaled flow is a smooth immersion. The ambient dilation
is a diffeomorphism because its scale is positive. -/
public theorem rescaled_immersion (T s : ℝ) (ht : materialTime T s ∈ U) :
    Manifold.IsImmersion I(n) I(n+1) ∞
      (PaperRescaling.position T (fun r q ↦ A.position (r,q)) s) := by
  let e := (LinearEquiv.smulOfNeZero ℝ V(n+1) (scale T s) (scale_pos T s).ne').toContinuousLinearEquiv
  exact (A.immersion _ ht).comp_diffeomorph e.toDiffeomorph

/-- The normal remains a unit normal of the rescaled immersion and the scalar in
Corollary 3.2 is its signed mean curvature computed on the native tangent space. -/
public theorem rescaled_normal_and_trace (T s : ℝ) (hU : IsOpen U) (ht : materialTime T s ∈ U)
    (p : P) (b : Module.Basis (Fin n) ℝ (TangentSpace I(n) p)) :
    let t := materialTime T s
    let F := PaperRescaling.position T (fun r q ↦ A.position (r,q)) s
    let N := fun q ↦ A.normal (t,q)
    ‖N p‖ = 1 ∧ (∀ v, ⟪ambientDifferential (n := n) F p v, N p⟫_ℝ = 0) ∧
      meanCurvature T (fun r q ↦ A.mean (r,q)) s p =
        ∑ i, ⟪dualTangent (fun j ↦ ambientDifferential (n := n) F p (b j)) i,
          ambientDifferential (n := n) N p (b i)⟫_ℝ := by
  dsimp only
  refine ⟨A.unit _ ht p, fun v => ?_, ?_⟩
  · rw [rescaled_differential A T s hU ht, real_inner_smul_left, A.perpendicular _ ht, mul_zero]
  · simp only [rescaled_differential A T s hU ht, dualTangent_smul _ (scale_pos T s).ne',
      real_inner_smul_left, ← Finset.mul_sum, meanCurvature]
    rw [A.trace_mean _ ht p b]

/-- In every regular material chart the curvature of equation (3) is the genuine
spatial trace of the rescaled immersion. Its material derivative is equation (4)
with this trace, at the same material point. -/
public theorem rescaled_chart_geometry_and_velocity {T s : ℝ} (hU : IsOpen U)
    (ht : materialTime T s ∈ U) {c : (Fin n → ℝ) → P}
    (hc : ContMDiff 𝓘(ℝ, Fin n → ℝ) I(n) ∞ c) (ho : IsOpenEmbedding c)
    {u : P → (Fin n → ℝ)} (hl : LeftInverse u c)
    (hu : ContMDiffOn I(n) 𝓘(ℝ, Fin n → ℝ) ∞ u (range c)) (x : Fin n → ℝ) :
    let t := materialTime T s
    let F := PaperRescaling.position T (fun r q ↦ A.position (r,q))
    let N := fun q ↦ A.normal (t,q)
    let H := spatialChartMeanCurvature (F s ∘ c) (N ∘ c) (fun i ↦ Pi.single i (1 : ℝ)) x
    meanCurvature T (fun r q ↦ A.mean (r,q)) s (c x) = H ∧
      HasDerivAt (fun v ↦ F v (c x)) ((-H) • N (c x) + F s (c x)) s := by
  dsimp only
  have h := meanCurvature_eq_chart T s (fun r q ↦ A.position (r,q)) (fun r q ↦ A.normal (r,q))
    (fun r q ↦ A.mean (r,q)) c (fun i ↦ Pi.single i (1 : ℝ)) x
    (A.chart_geometry hU ht hc ho hl hu x).2.2.2.2
  refine ⟨h, ?_⟩
  rw [← h]
  apply hasDerivAt_position T s (fun r q ↦ A.position (r,q)) (fun r q ↦ A.normal (r,q))
    (fun r q ↦ A.mean (r,q)) (c x)
  simpa only [zero_smul, zero_sub, neg_smul] using A.velocity _ ht (c x)

end SmoothHypersurfaceFlow
end LeanGeometry.Huisken1990
