module

public import LeanGeometry.Geometry.Kahler.FiberVarianceTrace
public import LeanGeometry.Geometry.Kahler.FiberVarianceLevi

/-! # Chart formula of the weighted complex Laplacian

In every holomorphic chart its negative is the complex Hessian
contracted with the inverse metric, plus a first-order term involving
the logarithm of the volume ratio. Neither compactness nor positivity
of the Ricci form is needed for this formula.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix Complex Filter
open scoped ContDiff Manifold ComplexOrder Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private theorem drift_change (hw : IsPositiveForm w) (r : FunR) (u : FunC) (e q : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ q.val.source) :
    holomorphicPart (fderiv ℝ (r ∘ e.val.symm) z) (hw.chartBarGradient u e z) =
      holomorphicPart (fderiv ℝ (r ∘ q.val.symm) (q.val (e.val.symm z)))
        (hw.chartBarGradient u q (q.val (e.val.symm z))) := by
  let P := q.val ∘ e.val.symm
  have h : r ∘ e.val.symm =ᶠ[𝓝 z] (r ∘ q.val.symm) ∘ P := by
    filter_upwards [(e.val.continuousAt_symm hz).eventually
      (q.val.open_source.eventually_mem hx)] with y hy
    simp only [P, Function.comp_apply, q.val.left_inv hy]
  have hp : DifferentiableAt ℂ P z := (chart_change_contDiffAt e q hz hx).differentiableAt (by simp)
  have hr : DifferentiableAt ℝ (r ∘ q.val.symm) (P z) :=
    (smooth_in_chart r q (q.val.map_source hx)).differentiableAt (by simp)
  have ht (v : V) : fderiv ℝ (r ∘ e.val.symm) z v =
      fderiv ℝ (r ∘ q.val.symm) (P z) (fderiv ℂ P z v) := by
    rw [h.fderiv_eq, fderiv_comp z hr (hp.restrictScalars ℝ), hp.fderiv_restrictScalars ℝ]
    rfl
  have hu : fderiv ℂ P z (hw.chartBarGradient u e z) = hw.chartBarGradient u q (P z) :=
    hw.chartBarGradient_change u e q hz hx
  apply Complex.ext <;> simp only [holomorphicPart, LinearMap.coe_mk, AddHom.coe_mk,
    ht, map_smul, hu] <;> rfl

/-- The metric density accounts for all derivatives of the inverse
metric, leaving precisely the first derivative of the log ratio. -/
theorem fiberDivergence_barGradient (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    (u : FunC) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    fiberDivergence (Real.log ∘ Ω.density e) (hw.chartBarGradient u e) z =
      ((metricMatrix w e z)⁻¹ * complexLeviMatrix (u ∘ e.val.symm) z).trace +
        holomorphicPart (fderiv ℝ (volumeLogRatio Ω hw.volume ∘ e.val.symm) z)
          (hw.chartBarGradient u e z) := by
  let L := Real.log ∘ Ω.density e
  let H := Real.log ∘ hw.volume.density e
  let h (y : V) := Real.log (metricMatrix w e y).det.re
  let Z := hw.chartBarGradient u e
  have hb : barCoeffs (u ∘ e.val.symm) =ᶠ[𝓝 z] fun y ↦ metricMatrix w e y *ᵥ Z y := by
    filter_upwards [e.val.open_target.mem_nhds hz] with y hy
    have hdet := isUnit_iff_ne_zero.mpr (hw.posDef e hy).det_pos.ne'
    simp only [Z, chartBarGradient, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  have hm : fiberDivergence h Z z =
      ((metricMatrix w e z)⁻¹ * complexLeviMatrix (u ∘ e.val.symm) z).trace :=
    hw.fiberDivergence_metric e hz ((hw.chartBarGradient_smooth u e hz).differentiableAt (by simp)) hb
  have hh : h =ᶠ[𝓝 z] H := (e.val.open_target.eventually_mem hz).mono fun _ hy ↦
    congrArg Real.log (hw.volume_apply e hy).symm
  have hr : volumeLogRatio Ω hw.volume ∘ e.val.symm =ᶠ[𝓝 z] L - H :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ logDensityDiff_chart Ω hw.volume e hy
  have hl : DifferentiableAt ℝ L z := (volume_log_smooth Ω e hz).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ H z := (volume_log_smooth hw.volume e hz).differentiableAt (by simp)
  have hp : holomorphicPart (fderiv ℝ L z) (Z z) =
      holomorphicPart (fderiv ℝ H z) (Z z) +
      holomorphicPart (fderiv ℝ (volumeLogRatio Ω hw.volume ∘ e.val.symm) z) (Z z) := by
    rw [hr.fderiv_eq, fderiv_sub hl hd]
    apply Complex.ext <;>
      simp only [holomorphicPart, LinearMap.coe_mk, AddHom.coe_mk, _root_.sub_apply,
        Complex.add_re, Complex.add_im] <;> ring
  change fiberDivergence L Z z = _ + _
  rw [← hm, fiberDivergence, fiberDivergence, hh.fderiv_eq, hp, add_assoc]

/-- The local formula for any holomorphic chart of the atlas. -/
theorem fiberLaplacian_apply (hw : IsPositiveForm w) (Ω : PositiveVolume n X) (u : FunC)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    hw.fiberLaplacian Ω u (e.val.symm z) =
      -fiberDivergence (Real.log ∘ Ω.density e) (hw.chartBarGradient u e) z := by
  let q := achart V (e.val.symm z)
  have hx : e.val.symm z ∈ q.val.source := mem_chart_source _ _
  change -fiberDivergence (Real.log ∘ Ω.density q) (hw.chartBarGradient u q)
    (q.val (e.val.symm z)) = _
  rw [hw.fiberDivergence_barGradient Ω u e hz,
    hw.fiberDivergence_barGradient Ω u q (q.val.map_source hx),
    hw.complexLeviMatrix_trace_change u e q hz hx,
    hw.drift_change (volumeLogRatio Ω hw.volume) u e q hz hx]

end LeanGeometry.Kahler.IsPositiveForm
