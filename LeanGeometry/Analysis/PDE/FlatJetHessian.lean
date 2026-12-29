module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Directional Hessian of a varying bilinear form

When the parameter has vanishing differential, its contribution to
the second derivative is linear in its Hessian. No symmetry of the
bilinear form is needed.
-/

public section

namespace LeanGeometry

open Filter
open scoped Topology ContDiff

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {z : E}

private theorem differentiableAt_fderiv_two {f : E → F} (h : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (fderiv ℝ f) z :=
  (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

private theorem sndFDeriv_eval {f : E → F} (h : ContDiffAt ℝ 2 f z) (v : E) :
    fderiv ℝ (fun x ↦ fderiv ℝ f x v) z v = fderiv ℝ (fderiv ℝ f) z v v := by
  rw [fderiv_clm_apply (differentiableAt_fderiv_two h) (differentiableAt_const v)]
  simp

private theorem sndFDeriv_apply {A : E → F →L[ℝ] H} {d : E → F}
    (hA : ContDiffAt ℝ 2 A z) (hd : ContDiffAt ℝ 2 d z) (v : E) :
    fderiv ℝ (fderiv ℝ (fun x ↦ A x (d x))) z v v =
      A z (fderiv ℝ (fderiv ℝ d) z v v) + fderiv ℝ A z v (fderiv ℝ d z v) +
      (fderiv ℝ A z v (fderiv ℝ d z v) + fderiv ℝ (fderiv ℝ A) z v v (d z)) := by
  have he : (fun x ↦ fderiv ℝ (fun y ↦ A y (d y)) x v) =ᶠ[𝓝 z]
      fun x ↦ A x (fderiv ℝ d x v) + fderiv ℝ A x v (d x) := by
    filter_upwards [hA.eventually (by simp), hd.eventually (by simp)] with x hx hy
    rw [fderiv_clm_apply (hx.differentiableAt (by simp)) (hy.differentiableAt (by simp))]
    rfl
  have hA₁ := hA.differentiableAt (by simp)
  have hd₁ := hd.differentiableAt (by simp)
  have hA₂ := (differentiableAt_fderiv_two hA).clm_apply (differentiableAt_const v)
  have hd₂ := (differentiableAt_fderiv_two hd).clm_apply (differentiableAt_const v)
  rw [← sndFDeriv_eval (hA.clm_apply hd), he.fderiv_eq,
    fderiv_fun_add (hA₁.clm_apply hd₂) (hA₂.clm_apply hd₁), fderiv_clm_apply hA₁ hd₂,
    fderiv_clm_apply hA₂ hd₁]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, sndFDeriv_eval hd, sndFDeriv_eval hA]

private theorem sndFDeriv_comp_flat {B : F → H} {G : E → F} (hB : ContDiffAt ℝ 2 B (G z))
    (hG : ContDiffAt ℝ 2 G z) (h0 : fderiv ℝ G z = 0) (v : E) :
    fderiv ℝ (fderiv ℝ (fun x ↦ B (G x))) z v v =
      fderiv ℝ B (G z) (fderiv ℝ (fderiv ℝ G) z v v) := by
  have he : fderiv ℝ (fun x ↦ B (G x)) =ᶠ[𝓝 z]
      fun x ↦ (fderiv ℝ B (G x)).comp (fderiv ℝ G x) := by
    filter_upwards [hG.continuousAt.eventually (hB.eventually (by simp)),
      hG.eventually (by simp)] with x hx hy
    exact fderiv_fun_comp x (hx.differentiableAt (by simp)) (hy.differentiableAt (by simp))
  have h : DifferentiableAt ℝ (fun x ↦ fderiv ℝ B (G x)) z :=
    (differentiableAt_fderiv_two hB).comp z (hG.differentiableAt (by simp))
  rw [he.fderiv_eq, fderiv_clm_comp h (differentiableAt_fderiv_two hG)]
  simp [h0]

/-- Second derivative of a bilinear energy with a stationary parameter.
Both orders of the term involving the Hessian of the field are retained. -/
theorem sndFDeriv_flat_bilinear {B : F → H →L[ℝ] H →L[ℝ] ℝ} {G : E → F} {D : E → H}
    (hB : ContDiffAt ℝ 2 B (G z)) (hG : ContDiffAt ℝ 2 G z) (hD : ContDiffAt ℝ 2 D z)
    (h0 : fderiv ℝ G z = 0) (v : E) :
    fderiv ℝ (fderiv ℝ (fun x ↦ B (G x) (D x) (D x))) z v v =
      fderiv ℝ B (G z) (fderiv ℝ (fderiv ℝ G) z v v) (D z) (D z) +
      B (G z) (fderiv ℝ (fderiv ℝ D) z v v) (D z) +
      B (G z) (D z) (fderiv ℝ (fderiv ℝ D) z v v) +
      2 * B (G z) (fderiv ℝ D z v) (fderiv ℝ D z v) := by
  have h : ContDiffAt ℝ 2 (fun x ↦ B (G x)) z := hB.comp z hG
  rw [sndFDeriv_apply (h.clm_apply hD) hD, sndFDeriv_apply h hD,
    fderiv_clm_apply (h.differentiableAt (by simp)) (hD.differentiableAt (by simp)),
    sndFDeriv_comp_flat hB hG h0, fderiv_fun_comp z (hB.differentiableAt (by simp))
      (hG.differentiableAt (by simp))]
  simp [h0, two_mul]
  abel

end LeanGeometry
