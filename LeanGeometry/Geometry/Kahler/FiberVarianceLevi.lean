module

public import LeanGeometry.Geometry.Kahler.FiberVarianceEnergy

/-! # Levi matrix for complex-valued observations

Splitting a smooth complex function into real and imaginary parts
identifies its mixed derivatives with the complex-linear extension
of the real Levi matrix. In particular the trace against any inverse
Kähler metric is independent of chart.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex Filter
open scoped ContDiff Manifold Matrix.Norms.Elementwise ComplexOrder Topology

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

/-- Mixed derivatives, with the antiholomorphic index first. -/
@[expose] noncomputable def complexLeviMatrix (f : V → ℂ) (z : V) : M :=
  Matrix.of fun i j ↦ wirtinger (barCoeffs f) z (Pi.single j 1) i

theorem complexLeviMatrix_ofReal {f : V → ℝ} {z : V} (hf : ContDiffAt ℝ ∞ f z) :
    complexLeviMatrix (ofRealCLM ∘ f) z = leviMatrix (fderiv ℝ (fderiv ℝ f) z) := by
  have hd := (barCoeffs_smooth (ofRealCLM.contDiff.contDiffAt.comp z hf)).differentiableAt (by simp)
  refine Matrix.ext fun i j ↦ ?_
  rw [leviMatrix_eq_wirtinger_wirtingerBar (hf.of_le (by simp))]
  exact (wirtinger_comp_clm (ContinuousLinearMap.proj i : V →L[ℂ] ℂ) hd (Pi.single j 1)).symm

private theorem complexLeviMatrix_add_smul {f g : V → ℂ} {z : V}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) (c : ℂ) :
    complexLeviMatrix (f + c • g) z = complexLeviMatrix f z + c • complexLeviMatrix g z := by
  have h : barCoeffs (f + c • g) =ᶠ[𝓝 z] barCoeffs f + c • barCoeffs g := by
    have hf' : ContDiffAt ℝ 1 f z := hf.of_le (by simp)
    have hg' : ContDiffAt ℝ 1 g z := hg.of_le (by simp)
    filter_upwards [hf'.eventually (by simp), hg'.eventually (by simp)] with y hy hy'
    have hd := hy'.differentiableAt_one
    rw [barCoeffs_add (hy.differentiableAt_one) (hd.const_smul c), barCoeffs_smul hd]
    rfl
  have hd := (barCoeffs_smooth hf).differentiableAt (by simp)
  have hd' := (barCoeffs_smooth hg).differentiableAt (by simp)
  refine Matrix.ext fun i j ↦ ?_
  simp only [complexLeviMatrix, of_apply, Matrix.add_apply, Matrix.smul_apply,
    wirtinger, h.fderiv_eq (𝕜 := ℝ), fderiv_add hd (hd'.const_smul c), fderiv_const_smul hd',
    _root_.add_apply, _root_.smul_apply, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- Complex linear extension of the Levi matrix. -/
theorem complexLeviMatrix_split {f : V → ℂ} {z : V} (hf : ContDiffAt ℝ ∞ f z) :
    complexLeviMatrix f z = leviMatrix (fderiv ℝ (fderiv ℝ (fun y ↦ (f y).re)) z) +
      I • leviMatrix (fderiv ℝ (fderiv ℝ (fun y ↦ (f y).im)) z) := by
  have hr := reCLM.contDiff.contDiffAt.comp z hf
  have hi := imCLM.contDiff.contDiffAt.comp z hf
  have he : f = ofRealCLM ∘ (reCLM ∘ f) + I • (ofRealCLM ∘ (imCLM ∘ f)) := by
    funext y
    change f y = ((f y).re : ℂ) + I * ((f y).im : ℂ)
    rw [mul_comm, re_add_im]
  conv_lhs => rw [he]
  rw [complexLeviMatrix_add_smul (ofRealCLM.contDiff.contDiffAt.comp z hr)
    (ofRealCLM.contDiff.contDiffAt.comp z hi), complexLeviMatrix_ofReal hr, complexLeviMatrix_ofReal hi]
  rfl

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Coordinate change of the contracted complex Hessian. -/
theorem IsPositiveForm.complexLeviMatrix_trace_change (hw : IsPositiveForm w)
    (u : FunC) (e q : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hx : e.val.symm z ∈ q.val.source) :
    ((metricMatrix w e z)⁻¹ * complexLeviMatrix (u ∘ e.val.symm) z).trace =
    ((metricMatrix w q (q.val (e.val.symm z)))⁻¹ *
      complexLeviMatrix (u ∘ q.val.symm) (q.val (e.val.symm z))).trace := by
  let r : FunR := ⟨fun x ↦ (u x).re, reCLM.contDiff.comp_contMDiff u.contMDiff⟩
  let s : FunR := ⟨fun x ↦ (u x).im, imCLM.contDiff.comp_contMDiff u.contMDiff⟩
  have he (a : Chart n X) {y : V} (hy : y ∈ a.val.target) :
      complexLeviMatrix (u ∘ a.val.symm) y =
        metricMatrix (ddC n X r) a y + I • metricMatrix (ddC n X s) a y := by
    rw [complexLeviMatrix_split (smooth_complex_in_chart u a hy), metricMatrix_ddC r a hy,
      metricMatrix_ddC s a hy]
    rfl
  let J := LinearMap.toMatrix' (fderiv ℂ (q.val ∘ e.val.symm) z).toLinearMap
  have hJ : IsUnit J.det := by
    have h := (hw.posDef e hz).det_pos.ne'
    rw [metricMatrix_change w e q hz hx, det_mul] at h
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h)
  have hJ' : IsUnit Jᴴ.det := by rw [det_conjTranspose]; exact hJ.star
  have ht (b : ↥(closedForms n X)) :
      ((metricMatrix w e z)⁻¹ * metricMatrix b e z).trace =
        ((metricMatrix w q (q.val (e.val.symm z)))⁻¹ *
          metricMatrix b q (q.val (e.val.symm z))).trace := by
    rw [metricMatrix_change w e q hz hx, metricMatrix_change b e q hz hx]
    simp only [Matrix.mul_inv_rev, Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul_cancel_left Jᴴ _ hJ', ← Matrix.mul_assoc _ _ J,
      ← Matrix.mul_assoc, trace_mul_cycle, J.mul_nonsing_inv hJ, Matrix.one_mul]
  rw [he e hz, he q (q.val.map_source hx)]
  simp only [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, ht]

end LeanGeometry.Kahler
