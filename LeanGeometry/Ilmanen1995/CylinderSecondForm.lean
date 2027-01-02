module

public import LeanGeometry.Ilmanen1995.CylinderMCF
public import LeanGeometry.Ilmanen1995.MaterialSliceCurvature
import all LeanGeometry.Ilmanen1995.CylinderArclength
import all LeanGeometry.Ilmanen1995.CylinderEmbedding
import all LeanGeometry.Ilmanen1995.CylinderMCF
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! # Curvature of any regular material presentation of the cylinder -/

namespace LeanGeometry.Ilmanen1995.ShrinkingCylinder

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold InnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ × ℝ
local notation "frame" => (![(1,0),(0,1)] : Fin 2 → P)
local notation "basis" => Module.Basis.finTwoProd ℝ
variable {R : ℝ}

private theorem arc_mixed (hR : 0 < R) (x v : P) :
    fderiv ℝ (fderiv ℝ (arc R)) x v (0,1) = 0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (arc R)) x :=
    ((arc_smooth R).contDiffAt.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have he : fderiv ℝ (fun y ↦ fderiv ℝ (arc R) y (0,1)) x v =
      fderiv ℝ (fderiv ℝ (arc R)) x v (0,1) := by
    rw [fderiv_clm_apply hd (differentiableAt_const (0,1))]
    simp
  rw [← he]
  simp [arc_deriv hR]

private theorem arc_second_sq (hR : 0 < R) (x : P) :
    chartSecondFundamentalSq (arc R) frame x = (R⁻¹)^2 := by
  have horth : radial (x.1 / R) ∈
      (Submodule.span ℝ (range fun i ↦ fderiv ℝ (arc R) x (frame i)))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    induction hy using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i,rfl⟩ := hw
      simp only [arc_deriv hR,radial,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]
      fin_cases i <;> simp
      ring
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left,ha,hb,add_zero]
    | smul a b _ hb => rw [real_inner_smul_left,hb,mul_zero]
  have hn : ‖radial (x.1/R)‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [radial,Fin.sum_univ_three,Real.norm_eq_abs]
  have he : fderiv ℝ (fderiv ℝ (arc R)) x (0,1) (1,0) = 0 :=
    ((arc_smooth R).contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _ |>.trans
      (arc_mixed hR x (1,0))
  rw [chartSecondFundamentalSq_eq_sum_norm_sq _ _ _ (arc_orthonormal hR x)]
  simp [-Submodule.starProjection_orthogonal_val,chartNormalHessian,Fin.sum_univ_two,
    arc_mixed hR,he,arc_second hR,Submodule.starProjection_eq_self_iff.mpr horth,
    norm_smul,mul_pow,hn]

private theorem curvature_of_reparametrization {F : P → E} {φ : P → P} {x : P}
    (hφ : ContDiffAt ℝ 2 φ x) (hF : ContDiffAt ℝ 2 F (φ x))
    (hi : Injective (fderiv ℝ (F ∘ φ) x)) :
    chartSecondFundamentalSq (F ∘ φ) basis x = chartSecondFundamentalSq F basis (φ x) := by
  rw [fderiv_comp x (hF.differentiableAt (by decide)) (hφ.differentiableAt (by decide))] at hi
  have hinj : Injective (fderiv ℝ φ x) :=
    fun _ _ he ↦ hi (congrArg (fderiv ℝ F (φ x)) he)
  have hbij : Bijective (fderiv ℝ φ x) :=
    ⟨hinj,(LinearMap.injective_iff_surjective (f := (fderiv ℝ φ x).toLinearMap)).mp hinj⟩
  have hImm : Injective (fderiv ℝ F (φ x)) := by
    intro a b he
    obtain ⟨u,rfl⟩ := hbij.2 a
    obtain ⟨v,rfl⟩ := hbij.2 b
    exact congrArg (fderiv ℝ φ x) (hi he)
  exact chartSecondFundamentalSq_comp_basis hφ hF hbij hImm basis basis

private theorem slice_second_sq (hR : 0 < R) (x : M) :
    chartSecondFundamentalSq (slice R ∘ (chartAt P x).symm) basis x.val = (R⁻¹)^2 := by
  obtain ⟨z,hz⟩ := polar_cover hR x
  have hx : polar R z ∈ (chartAt P x).target := by
    rw [hz]
    exact (chartAt P x).map_source (mem_chart_source P x)
  have hG : ContDiffAt ℝ 2 (slice R ∘ (chartAt P x).symm) (polar R z) :=
    ((contDiffOn_comp_nativeChartInverse _ ((slice_smooth R).of_le (by simp)) x).contDiffAt
      ((chartAt P x).open_target.mem_nhds hx)).of_le (by decide)
  have hφ : ContDiffAt ℝ 2 (polar R) z := by unfold polar; fun_prop
  have hcurv := curvature_of_reparametrization hφ hG (by rw [chart_arc]; exact arc_immersion hR z)
  rw [chart_arc,hz] at hcurv
  rw [← hcurv,show ⇑basis = frame by funext i; fin_cases i <;> simp]
  exact arc_second_sq hR z

public theorem second_sq_of_range (hR : 0 < R) (S : ProperImmersedSurfaceSlice M E)
    (hr : range S.position = cylinder R) (m : M) :
    S.secondFundamentalSq m = (R⁻¹)^2 := by
  obtain ⟨i,hi⟩ := S.cover m
  let F := S.position ∘ S.inverse i
  let q := S.charts i m
  have hq : q ∈ (S.charts i).target := (S.charts i).map_source hi
  have hF : ContDiffAt ℝ 2 F q := (S.smooth i).contDiffAt ((S.charts i).open_target.mem_nhds hq)
  have hinj : Injective (fderiv ℝ F q) :=
    LinearMap.injective_of_linearIndependent (f := (fderiv ℝ F q).toLinearMap)
      (by rw [show frame = ⇑basis by funext j; fin_cases j <;> simp,(basis).span_eq])
      (S.frameIndependent i q hq)
  let φ := recover R ∘ F
  have hv (y : P) : ∃ x : M, slice R x = F y ∧ φ y = x.val := by
    have hy : F y ∈ range (slice R) :=
      (hr.trans (range_slice hR).symm) ▸ Set.mem_range_self (S.inverse i y)
    obtain ⟨x,hx⟩ := hy
    exact ⟨x,hx,by unfold φ; rw [comp_apply,← hx]; exact congrFun (recover_slice hR) x⟩
  obtain ⟨x,_,hx⟩ := hv q
  let G := slice R ∘ (chartAt P x).symm
  have he : G ∘ φ = F := by
    funext y
    obtain ⟨w,hw,hy⟩ := hv y
    rw [comp_apply,hy]
    change slice R ((chartAt P x).symm ((chartAt P x) w)) = F y
    rw [(chartAt P x).left_inv (mem_chart_source P w),hw]
  have hφ : ContDiffAt ℝ 2 φ q :=
    ((recover_smooth R).of_le (by simp)).contDiffAt.comp q hF
  have hG : ContDiffAt ℝ 2 G (φ q) := by
    rw [hx]
    exact ((contDiffOn_comp_nativeChartInverse _ ((slice_smooth R).of_le (by simp)) x).contDiffAt
      ((chartAt P x).open_target.mem_nhds ((chartAt P x).map_source
        (mem_chart_source P x)))).of_le (by decide)
  have hh := curvature_of_reparametrization hφ hG (by rw [he]; exact hinj)
  rw [he,hx] at hh
  rw [S.secondFundamentalSq_eq_chart hi]
  exact hh.trans (slice_second_sq hR x)

end LeanGeometry.Ilmanen1995.ShrinkingCylinder
