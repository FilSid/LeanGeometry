module

public import LeanGeometry.Ilmanen1995.CylinderEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! # The arclength-height cover of the circular cylinder -/

noncomputable section
namespace LeanGeometry.Ilmanen1995.ShrinkingCylinder

open MeasureTheory Set Function Filter Metric Topology
open scoped Manifold ContDiff ENNReal Topology InnerProductSpace

local notation "P" => ℝ × ℝ
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "frame" => (![(1,0),(0,1)] : Fin 2 → P)

variable {R : ℝ}

@[expose] public def radial (a : ℝ) : E := !₂[Real.cos a, Real.sin a, 0]
@[expose] public def arc (R : ℝ) (x : P) : E :=
  !₂[R * Real.cos (x.1 / R), R * Real.sin (x.1 / R), x.2]

public theorem arc_smooth (R : ℝ) : ContDiff ℝ ∞ (arc R) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ fun x : P ↦ R * Real.cos (x.1 / R)
    fun_prop
  · change ContDiff ℝ ∞ fun x : P ↦ R * Real.sin (x.1 / R)
    fun_prop
  · exact contDiff_snd

private theorem coord_deriv {F : P → E} {x : P} (h : DifferentiableAt ℝ F x)
    (v : P) (i : Fin 3) :
    fderiv ℝ F x v i = fderiv ℝ (fun y ↦ F y i) x v := by
  let q := EuclideanSpace.proj (𝕜 := ℝ) i
  change q (fderiv ℝ F x v) = fderiv ℝ (q ∘ F) x v
  rw [fderiv_comp x q.differentiableAt h, q.hasFDerivAt.fderiv]
  rfl

public theorem arc_deriv (hR : 0 < R) (x v : P) :
    fderiv ℝ (arc R) x v =
      !₂[-Real.sin (x.1 / R) * v.1, Real.cos (x.1 / R) * v.1, v.2] := by
  have h : HasFDerivAt (fun z : P ↦ z.1 / R)
      (R⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) x := by
    simp only [div_eq_inv_mul]
    exact (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_mul _
  ext i
  rw [coord_deriv ((arc_smooth R).differentiable (by simp) x)]
  fin_cases i
  · change fderiv ℝ (fun y : P ↦ R * Real.cos (y.1 / R)) x v = -Real.sin (x.1 / R) * v.1
    rw [(h.cos.const_mul R).fderiv]
    simp only [smul_apply, smul_eq_mul, show ContinuousLinearMap.fst ℝ ℝ ℝ v = v.1 from rfl]
    field_simp
  · change fderiv ℝ (fun y : P ↦ R * Real.sin (y.1 / R)) x v = Real.cos (x.1 / R) * v.1
    rw [(h.sin.const_mul R).fderiv]
    simp only [smul_apply, smul_eq_mul, show ContinuousLinearMap.fst ℝ ℝ ℝ v = v.1 from rfl]
    field_simp
  · change fderiv ℝ (fun y : P ↦ y.2) x v = v.2
    rw [hasFDerivAt_snd.fderiv]
    rfl

public theorem arc_orthonormal (hR : 0 < R) (x : P) :
    Orthonormal ℝ (fun i ↦ fderiv ℝ (arc R) x (frame i)) := by
  rw [orthonormal_iff_ite]
  intro i j
  simp only [arc_deriv hR, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;> simp [← sq, Real.sin_sq_add_cos_sq]

public theorem arc_immersion (hR : 0 < R) (x : P) :
    Injective (fderiv ℝ (arc R) x) := by
  have he : frame = ⇑(Module.Basis.finTwoProd ℝ) := by funext i; fin_cases i <;> simp
  exact LinearMap.injective_of_linearIndependent (f := (fderiv ℝ (arc R) x).toLinearMap)
    (by rw [he, (Module.Basis.finTwoProd ℝ).span_eq]) (arc_orthonormal hR x).linearIndependent

private theorem arc_second (hR : 0 < R) (x v : P) :
    fderiv ℝ (fderiv ℝ (arc R)) x v v =
      (-R⁻¹ * v.1 ^ 2) • radial (x.1 / R) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (arc R)) x :=
    ((arc_smooth R).contDiffAt.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have he : fderiv ℝ (fun y ↦ fderiv ℝ (arc R) y v) x v =
      fderiv ℝ (fderiv ℝ (arc R)) x v v := by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  have h : HasFDerivAt (fun z : P ↦ z.1 / R)
      (R⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) x := by
    simp only [div_eq_inv_mul]
    exact (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_mul _
  rw [← he]
  ext i
  rw [coord_deriv (hd.clm_apply (differentiableAt_const v))]
  simp_rw [arc_deriv hR]
  fin_cases i
  · change fderiv ℝ (fun y : P ↦ -Real.sin (y.1 / R) * v.1) x v =
      (-R⁻¹ * v.1 ^ 2) * Real.cos (x.1 / R)
    erw [(h.sin.neg.mul_const v.1).fderiv]
    simp only [neg_apply, smul_apply, smul_eq_mul, show ContinuousLinearMap.fst ℝ ℝ ℝ v = v.1 from rfl]
    ring
  · change fderiv ℝ (fun y : P ↦ Real.cos (y.1 / R) * v.1) x v =
      (-R⁻¹ * v.1 ^ 2) * Real.sin (x.1 / R)
    rw [(h.cos.mul_const _).fderiv]
    simp only [smul_apply, smul_eq_mul, show ContinuousLinearMap.fst ℝ ℝ ℝ v = v.1 from rfl]
    ring
  · change fderiv ℝ (fun _ : P ↦ v.2) x v = (-R⁻¹ * v.1 ^ 2) * 0
    simp

public theorem arc_curvature (hR : 0 < R) (x : P) :
    chartMeanCurvatureVector (arc R) frame x = -R⁻¹ • radial (x.1 / R) := by
  let v := fun i ↦ fderiv ℝ (arc R) x (frame i)
  have hgram : Matrix.gram ℝ v = 1 := by
    ext i j
    simpa only [Matrix.gram_apply, Matrix.one_apply] using
      orthonormal_iff_ite.mp (arc_orthonormal hR x) i j
  have horth : radial (x.1 / R) ∈ (Submodule.span ℝ (range v))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    induction hy using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      simp only [v, arc_deriv hR, radial, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_succ]
      fin_cases i <;> simp
      ring
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul a b _ hb => rw [real_inner_smul_left, hb, mul_zero]
  unfold chartMeanCurvatureVector
  dsimp only
  unfold v at hgram
  rw [hgram]
  unfold v at horth
  simp [-Submodule.starProjection_orthogonal_val, Fin.sum_univ_two, Matrix.one_apply, arc_second hR,
    Submodule.starProjection_eq_self_iff.mpr horth]

end LeanGeometry.Ilmanen1995.ShrinkingCylinder
