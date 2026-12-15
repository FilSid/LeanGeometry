module

public import LeanGeometry.Ilmanen1995.RadialVariationTests
public import LeanGeometry.Ilmanen1995.CriticalSurfaceDensityEstimate
import all LeanGeometry.Ilmanen1995.RadialVariationTests
import all LeanGeometry.Ilmanen1995.MaterialSphereFlux
import all LeanGeometry.Ilmanen1995.ExteriorShellCoarea
import all LeanGeometry.Ilmanen1995.RegularBallSignedCurvature
import all LeanGeometry.Ilmanen1995.CriticalSurfaceDensityEstimate
import all LeanGeometry.Ilmanen1995.SlicewiseGaussianVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # Tangential divergence of the radial primitive test field -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace ENNReal Manifold unitInterval

local notation "Plane" => ℝ × ℝ
local notation "std" => Module.Basis.finTwoProd ℝ
local notation "J°" => Ioo (0 : ℝ) 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
namespace ProperImmersedSurfaceSlice

local notation "J" => Ioo (1 : ℝ) 2

variable {w : ℝ → ℝ} (hw : Continuous w) (hs : HasCompactSupport w) (hJ : tsupport w ⊆ J)

include hw hs hJ in
omit [FiniteDimensional ℝ E] in
private theorem radial_test_contDiff (y : E) :
    ContDiff ℝ 1 (fun x : E ↦ testTail w ‖x-y‖) := by
  have he : (fun x : E ↦ testTail w ‖x-y‖) =
      testTail w ∘ smoothAnnularRadius ∘ (fun x : E ↦ x-y) := by
    funext x
    simp only [comp_apply]
    rcases le_total 1 ‖x-y‖ with h | h
    · rw [smoothAnnularRadius_eq_norm _ h]
    rw [testTail_one h,testTail_one ((smoothAnnularRadius_le_iff _ le_rfl).mpr h)]
  rw [he]
  exact (testTail_contDiff hw hs hJ).comp (contDiff_smoothAnnularRadius.comp
    (contDiff_id.sub contDiff_const))

private theorem unit_projection_pairing (P : SurfacePlane E) {v : E} (hv : v ≠ 0) :
    ⟪‖v‖⁻¹ • v,P.val v⟫_ℝ = ‖v‖ * ‖P.val (‖v‖⁻¹ • v)‖^2 := by
  obtain ⟨V,_,he⟩ := P.property
  rw [← he]
  have hh := V.starProjection_inner_eq_zero v _ (V.starProjection_apply_mem v)
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at hh
  rw [real_inner_smul_left,sub_eq_zero.mp hh,map_smul,norm_smul,Real.norm_of_nonneg (by positivity)]
  field_simp [norm_ne_zero_iff.mpr hv]

include hw hs hJ in
private theorem radial_test_derivative (y z : E) (P : SurfacePlane E) :
    fderiv ℝ (fun x : E ↦ testTail w ‖x-y‖) z (P.val (z-y)) =
      -w ‖z-y‖ * (‖z-y‖ * ‖P.val (‖z-y‖⁻¹ • (z-y))‖^2) := by
  by_cases h : z-y = 0
  · simp [h]
  let f := fun x : E ↦ x-y
  have hf : DifferentiableAt ℝ f z := differentiableAt_id.sub_const y
  have hd := (hasDerivAt_testTail hw hs hJ ‖f z‖).comp_hasFDerivAt z (hf.norm ℝ h).hasFDerivAt
  have hd' : fderiv ℝ (fun x : E ↦ testTail w ‖x-y‖) z =
      -w ‖f z‖ • fderiv ℝ (fun x ↦ ‖f x‖) z := hd.fderiv
  rw [hd',_root_.smul_apply,smul_eq_mul,fderiv_norm_comp_apply_eq_inner hf h,
    show fderiv ℝ f z = ContinuousLinearMap.id ℝ E from ((hasFDerivAt_id z).sub_const y).fderiv,
    ContinuousLinearMap.id_apply]
  exact congrArg (-w ‖z-y‖ * ·) (unit_projection_pairing P h)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  {S : ProperImmersedSurfaceSlice M E} {y : E} (K : S.RadialCoareaKernel y 1)

include hw hs hJ in
private theorem radial_test_divergence (x : M) :
    let Y := fun z : E ↦ testTail w ‖z-y‖ • (z-y)
    surfaceVarifoldDivergence Y (S.position x,S.tangentPlane x) +
      ⟪S.meanCurvature x,Y (S.position x)⟫_ℝ =
    testTail w ‖S.position x-y‖ * (2 + ⟪S.meanCurvature x,S.position x-y⟫_ℝ) -
      w ‖S.position x-y‖ * (‖S.position x-y‖ * ‖K.gradient x‖^2) := by
  dsimp only
  rw [surfaceVarifoldDivergence_smul_centered (radial_test_contDiff hw hs hJ y).differentiable_one y,
    real_inner_smul_right]
  dsimp only
  rw [radial_test_derivative hw hs hJ]
  by_cases he : 1 < ‖S.position x-y‖
  · rw [exterior_gradient_projection K he]
    ring
  have hw0 : w ‖S.position x-y‖ = 0 := notMem_support.mp fun hh ↦ he (hJ (subset_tsupport w hh)).1
  rw [hw0]
  ring

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
