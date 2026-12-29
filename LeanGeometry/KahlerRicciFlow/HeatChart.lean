module

public import LeanGeometry.KahlerRicciFlow.LinearHeatBound
public import LeanGeometry.Geometry.Kahler.MetricDensity
public import LeanGeometry.Geometry.Complex.LeviTransform
import LeanGeometry.Geometry.Kahler.GlobalPotential

/-!
# The heat operator on twice differentiable potentials

Coordinate independence in the regularity class used before bootstrapping.
No differentiability of the spatial Hessian is needed.
-/

public section
namespace KAWA

open Set Filter Matrix
open scoped Manifold ContDiff Topology ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

local notation "V" => (Fin n → ℂ)

/-- The Levi matrix of a scalar in the given chart. -/
@[expose] noncomputable def chartLevi (u : X → ℝ) (e : Chart n X) (z : V) :=
  leviMatrix (fderiv ℝ (fderiv ℝ (u ∘ e.val.symm)) z)

/-- Pullback law at a point in a chart overlap for a C² scalar. -/
theorem chartLevi_change {u : X → ℝ} (e f : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hx : e.val.symm z ∈ f.val.source)
    (hu : ContDiffAt ℝ 2 (u ∘ f.val.symm) (f.val (e.val.symm z))) :
    let D := LinearMap.toMatrix' (fderiv ℂ (f.val ∘ e.val.symm) z).toLinearMap
    chartLevi u e z = Dᴴ * chartLevi u f (f.val (e.val.symm z)) * D := by
  have he : u ∘ e.val.symm =ᶠ[𝓝 z] (u ∘ f.val.symm) ∘ (f.val ∘ e.val.symm) := by
    filter_upwards [(e.val.continuousAt_symm hz).eventually (f.val.open_source.eventually_mem hx)]
      with a ha
    simp only [Function.comp_apply, f.val.left_inv ha]
  unfold chartLevi
  rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
  exact leviMatrix_comp_complex (f := u ∘ f.val.symm) (F := f.val ∘ e.val.symm) hu
    ((chart_change_contDiffAt e f hz hx).of_le (by simp))

variable [T2Space X] [CompactSpace X]

/-- The trace in the linearized logarithmic equation is independent of the
chart for C² data, even when the Hessian is only continuous. -/
theorem trace_chartLevi_change {w : ↥(closedForms n X)} (hw : IsKahler w)
    {u : X → ℝ} (e f : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hx : e.val.symm z ∈ f.val.source)
    (hu : ContDiffAt ℝ 2 (u ∘ f.val.symm) (f.val (e.val.symm z))) :
    ((metricMatrix w e z)⁻¹ * chartLevi u e z).trace =
      ((metricMatrix w f (f.val (e.val.symm z)))⁻¹ *
        chartLevi u f (f.val (e.val.symm z))).trace := by
  let D := LinearMap.toMatrix' (fderiv ℂ (f.val ∘ e.val.symm) z).toLinearMap
  have hD : IsUnit D.det := by
    have h := (metricMatrix_posDef hw e hz).det_pos.ne'
    rw [metricMatrix_change w e f hz hx, det_mul] at h
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h)
  have hD' : IsUnit Dᴴ.det := by rw [det_conjTranspose]; exact hD.star
  rw [metricMatrix_change w e f hz hx, chartLevi_change e f hz hx hu]
  simp only [Matrix.mul_inv_rev, Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul_cancel_left Dᴴ _ hD', ← Matrix.mul_assoc _ _ D,
    ← Matrix.mul_assoc, trace_mul_cycle, D.mul_nonsing_inv hD, Matrix.one_mul]

end KAWA
