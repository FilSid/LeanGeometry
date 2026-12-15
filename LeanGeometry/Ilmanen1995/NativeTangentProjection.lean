module

public import LeanGeometry.Ilmanen1995.ProjectionJacobianLower
public import LeanGeometry.Ilmanen1995.ImmersedImageTangentCone
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import LeanGeometry.Ilmanen1995.SmoothMaterialImmersionCharts
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Comparison with the tangent plane of the native immersion -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M : Type*} [TopologicalSpace M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M]
    [FiniteDimensional ℝ E]

/-- A slice may have been built using any regular system of material
coordinates. Its tangent projection agrees with the native chart.
Only the inverse of each slice chart is assumed smooth. -/
public theorem ProperImmersedSurfaceSlice.tangentPlane_val_eq_native
    (S : ProperImmersedSurfaceSlice M E)
    (hF : ContMDiff IP 𝓘(ℝ, E) 3 S.position)
    (hImm : ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) S.position x))
    (m : M) {x : M} (hx : x ∈ (chartAt Plane m).source) :
    let b := chartAt Plane m
    (S.tangentPlane x).val =
      (fderiv ℝ (S.position ∘ b.symm) (b x)).toLinearMap.range.starProjection := by
  intro b
  obtain ⟨i,hi⟩ := S.cover x
  let a := S.charts i
  let φ := a.symm.trans b
  have ha : a x ∈ a.target := a.map_source hi
  have hb : b x ∈ b.target := b.map_source hx
  have hx' : a x ∈ φ.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨ha, by simpa only [mem_preimage,a.left_inv hi] using hx⟩
  have he : φ (a x) = b x := by rw [OpenPartialHomeomorph.trans_apply,a.left_inv hi]
  have hd : DifferentiableAt ℝ φ (a x) := by
    have hv : ContMDiffAt IP IP ∞ a.symm (a x) :=
      (S.chartSmooth i).contMDiffAt (a.open_target.mem_nhds ha)
    have hg : ContMDiffOn IP IP ∞ b b.source := contMDiffOn_chart
    have hw : ContMDiffAt IP IP ∞ b (a.symm (a x)) := by
      rw [a.left_inv hi]
      exact hg.contMDiffAt (b.open_source.mem_nhds hx)
    exact (hw.comp _ hv).contDiffAt.differentiableAt (by simp)
  have heq : S.position ∘ S.inverse i =ᶠ[𝓝 (a x)] (S.position ∘ b.symm) ∘ φ :=
    (φ.open_source.eventually_mem hx').mono fun z hz ↦ by
      have hs : a.symm z ∈ b.source := hz.2
      change S.position (S.inverse i z) = S.position (b.symm (b (a.symm z)))
      rw [S.inverse_eq i hz.1,b.left_inv hs]
  have hg : DifferentiableAt ℝ (S.position ∘ b.symm) (φ (a x)) := by
    rw [he]
    exact ((contDiffOn_comp_nativeChartInverse _ hF m).contDiffAt
      (b.open_target.mem_nhds hb)).differentiableAt (by decide)
  rw [S.tangentPlane_val_eq_chart_range_starProjection hi]
  congr 1
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [heq.fderiv_eq (𝕜 := ℝ),fderiv_comp _ hg hd,he]
    rintro _ ⟨z,rfl⟩
    exact ⟨fderiv ℝ φ (a x) z,rfl⟩
  · exact (LinearEquiv.ofInjective _ (S.injective_position_fderiv i ha)).finrank_eq.symm.trans
      (LinearEquiv.ofInjective _ (injective_fderiv_comp_nativeChartInverse _ hF hImm m hb)).finrank_eq

end LeanGeometry.Ilmanen1995
