module

public import LeanGeometry.Ilmanen1995.SupportNormalCurvature
public import LeanGeometry.Ilmanen1995.LocalUnitSheetGraphs

/-! # Intrinsic curvature on local sheets without a common center -/

namespace LeanGeometry.Ilmanen1995
open Filter Function MeasureTheory Metric Set Topology
noncomputable section
local notation "P" => ℝ × ℝ
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {x : P} {V : Set P} {A : Set E} {q : E}
variable [BorelSpace E] {W : Measure (SurfaceVarifoldPoint E)} {θ : E → ℝ} {τ : A → SurfacePlane E}
  {s η : ℝ} {m : ℕ} {Y : Fin m → Measure (SurfaceVarifoldPoint E)}

/-- Continuity on the original open window, hence on the compact subset used
by the point selection argument. -/
public theorem HasLocalUnitSheets.continuousOn_supportMaxNormalCurvature
    (hc : HasLocalUnitSheets W θ q s η Y) (hg : HasSurfaceTangentGraph W A θ τ) (j : Fin m) :
    ContinuousOn (supportMaxNormalCurvature (surfaceVarifoldMass (Y j)).support)
      ((surfaceVarifoldMass (Y j)).support ∩ ball q s) := by
  intro y hy
  exact (hc.smooth_graph hg j hy).continuousWithinAt_supportMaxNormalCurvature.mono inter_subset_left

/-- This identifies curvature throughout the selected portion of the chart.
No special choice of its coordinates, orientation or size is needed. -/
public theorem HasLocalUnitSheets.frameGraphParam_curvature
    (hc : HasLocalUnitSheets W θ q s η Y) (hg : HasSurfaceTangentGraph W A θ τ) (j : Fin m)
    (e : OrthonormalBasis (Fin 3) ℝ E) {g : P → ℝ} (ho : IsOpen V) (h : ContDiffOn ℝ 2 g V)
    (hsub : frameGraphParam e g '' V ⊆ (surfaceVarifoldMass (Y j)).support)
    (hx : x ∈ V) (hx' : frameGraphParam e g x ∈ ball q s) :
    chartMaxNormalCurvature (frameGraphParam e g) x =
      supportMaxNormalCurvature (surfaceVarifoldMass (Y j)).support (frameGraphParam e g x) := by
  have hu := hc.smooth_graph hg j ⟨hsub (mem_image_of_mem _ hx), hx'⟩
  have hn := ho.mem_nhds hx
  refine hu.chartMaxNormalCurvature_eq ((contDiffOn_frameGraphParam e h).contDiffAt hn)
    (injective_fderiv_frameGraphParam e ((h.contDiffAt hn).differentiableAt (by simp))) ?_
  filter_upwards [hn] with y hy
  exact hsub (mem_image_of_mem _ hy)

end
end LeanGeometry.Ilmanen1995
