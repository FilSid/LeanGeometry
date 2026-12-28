module

public import LeanGeometry.Geometry.Kahler.FiberVarianceTrace
public import LeanGeometry.Geometry.Kahler.FiberVarianceCurvature
import LeanGeometry.Geometry.Kahler.MetricConjugate
import LeanGeometry.Geometry.Kahler.ChernSymmetry

/-! # Symmetry of the lowered antiholomorphic derivative

Differentiating the metric-duality equation for a complex gradient
gives two terms. The derivative of the metric is symmetric by the
Kähler condition. The remaining lowered vector derivative inherits
the symmetry of the pure antiholomorphic second derivative.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex Filter
open scoped ContDiff Manifold Matrix.Norms.Elementwise ComplexOrder Topology

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

/-- Antiholomorphic derivative of the vector field in a holomorphic chart. -/
@[expose] noncomputable def barJacobian (Z : V → V) (z : V) : M :=
  Matrix.of fun i j ↦ wirtingerBar Z z (Pi.single j 1) i

private theorem bar_comm {f : V → ℂ} {z : V} (hf : ContDiffAt ℝ 2 f z) (u v : V) :
    wirtingerBar (fun y ↦ wirtingerBar f y v) z u =
      wirtingerBar (fun y ↦ wirtingerBar f y u) z v := by
  have hs := hf.isSymmSndFDerivAt (by simp)
  rw [wirtingerBar, fderiv_wirtingerBar_apply hf, fderiv_wirtingerBar_apply hf]
  conv_rhs => rw [wirtingerBar, fderiv_wirtingerBar_apply hf, fderiv_wirtingerBar_apply hf,
    hs.eq v u, hs.eq v (I • u), hs.eq (I • v) u, hs.eq (I • v) (I • u)]
  simp only [smul_eq_mul]
  ring

private theorem barSymm {f : V → ℂ} {z : V} (hf : ContDiffAt ℝ ∞ f z) (i j : Fin n) :
    wirtingerBar (barCoeffs f) z (Pi.single i 1) j =
    wirtingerBar (barCoeffs f) z (Pi.single j 1) i := by
  have hd := (barCoeffs_smooth hf).differentiableAt (by simp)
  have he (v : V) (k : Fin n) : wirtingerBar (barCoeffs f) z v k =
      wirtingerBar (fun y ↦ wirtingerBar f y (Pi.single k 1)) z v :=
    (wirtingerBar_comp_clm (ContinuousLinearMap.proj k : V →L[ℂ] ℂ) hd v).symm
  rw [he, he, bar_comm (hf.of_le (by simp))]

theorem wirtingerBar_mulVec {A : V → M} {Z : V → V} {z : V}
    (hA : DifferentiableAt ℝ A z) (hZ : DifferentiableAt ℝ Z z) (v : V) :
    wirtingerBar (fun y ↦ A y *ᵥ Z y) z v =
      wirtingerBar A z v *ᵥ Z z + A z *ᵥ wirtingerBar Z z v := by
  unfold wirtingerBar
  erw [fderiv_matrix_mulVec_apply hA hZ v, fderiv_matrix_mulVec_apply hA hZ (I • v)]
  simp only [smul_mulVec, mulVec_smul, add_mulVec, mulVec_add, smul_add]
  exact add_add_add_comm _ _ _ _

namespace IsPositiveForm

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

theorem barGradient_barJacobian_symm (hw : IsPositiveForm w) (u : FunC)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    (metricMatrix w e z * barJacobian (hw.chartBarGradient u e) z)ᵀ =
      metricMatrix w e z * barJacobian (hw.chartBarGradient u e) z := by
  let Z := hw.chartBarGradient u e
  have hb : barCoeffs (u ∘ e.val.symm) =ᶠ[𝓝 z] fun y ↦ metricMatrix w e y *ᵥ Z y := by
    filter_upwards [e.val.open_target.mem_nhds hz] with y hy
    have hdet := isUnit_iff_ne_zero.mpr (hw.posDef e hy).det_pos.ne'
    simp only [Z, chartBarGradient, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  have hZ : DifferentiableAt ℝ Z z := (hw.chartBarGradient_smooth u e hz).differentiableAt (by simp)
  have hd (v : V) : wirtingerBar (barCoeffs (u ∘ e.val.symm)) z v =
      wirtingerBar (metricMatrix w e) z v *ᵥ Z z + metricMatrix w e z *ᵥ wirtingerBar Z z v := by
    rw [← wirtingerBar_mulVec ((metricMatrix_smooth w e hz).differentiableAt (by simp)) hZ]
    rw [wirtingerBar, wirtingerBar, hb.fderiv_eq]
  refine Matrix.ext fun i j ↦ ?_
  have h := barSymm (smooth_complex_in_chart u e hz) i j
  rw [hd, hd, Pi.add_apply, Pi.add_apply] at h
  have hm : (wirtingerBar (metricMatrix w e) z (Pi.single i 1) *ᵥ Z z) j =
      (wirtingerBar (metricMatrix w e) z (Pi.single j 1) *ᵥ Z z) i := by
    simp only [metricMatrix_wirtingerBar w e hz, mulVec, dotProduct, conjTranspose_apply,
      metricMatrix_wirtinger_symm w e hz i j]
  rw [hm] at h
  exact add_left_cancel h

/-- Nonnegative antiholomorphic derivative contribution in the Bochner formula. -/
theorem barGradient_bochner_nonneg (hw : IsPositiveForm w) (u : FunC)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    let B := barJacobian (hw.chartBarGradient u e) z
    0 ≤ (B * Bᵀᴴ).trace :=
  bochner_trace_nonneg (hw.posDef e hz) (hw.barGradient_barJacobian_symm u e hz)

end IsPositiveForm
end LeanGeometry.Kahler
