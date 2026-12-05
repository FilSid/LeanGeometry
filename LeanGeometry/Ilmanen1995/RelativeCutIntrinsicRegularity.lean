module

public import LeanGeometry.Ilmanen1995.RelativeCutGeometry
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Intrinsic differential on the original compact radial cuts -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The global auxiliary graph has a smooth squared radius on the
original manifold, because it is a smooth scalar function of the
original squared radius on the range strictly below the outer radius. -/
public theorem RelativeImmersedSurfaceSlice.contMDiff_graph_sqRadius
    {y : E} {R : ℝ} (S : RelativeImmersedSurfaceSlice M E y R) (a : ℝ) (hR : 0 < R)
    (hρ : ContMDiff IP IR 2 (fun x ↦ ‖S.position x-y‖ ^ 2)) :
    ContMDiff IP IR 2
      (fun x ↦ ‖relativeCutGraph y a R (S.position x) - orthogonalInclusion y‖ ^ 2) := by
  have hH : ContDiffOn ℝ 2 (cutExtensionHeight a R) (Iio (R ^ 2)) := by
    unfold cutExtensionHeight
    exact (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn.div
      (contDiff_const.sub contDiff_id).contDiffOn (fun s hs ↦ sub_ne_zero.mpr hs.ne')
  have hOuter := (contDiffOn_id.add (hH.pow 2)).contMDiffOn
  have hRange : MapsTo (fun x ↦ ‖S.position x-y‖ ^ 2) univ (Iio (R ^ 2)) := by
    intro x _
    apply (sq_lt_sq₀ (norm_nonneg _) hR.le).2
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp (S.immersion x).property
  rw [← contMDiffOn_univ] at hρ ⊢
  convert hOuter.comp hρ hRange using 1
  funext x
  exact norm_sub_relativeCutGraph_sq y (S.position x) a R

end LeanGeometry.Ilmanen1995
