module

public import LeanGeometry.Ilmanen1995.RegularBallFluxIdentity
import all LeanGeometry.Ilmanen1995.RegularBallFluxIdentity
import all LeanGeometry.Ilmanen1995.RegularBallEulerFlux
import all LeanGeometry.Ilmanen1995.RegularBallSignedCurvature
import all LeanGeometry.Ilmanen1995.RegularBallBoundaryComponents
import all LeanGeometry.Ilmanen1995.MaterialSphereFlux
import all LeanGeometry.Ilmanen1995.ExteriorShellCoarea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # A weighted average for the signed error and the Fenchel majorant -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace ENNReal Manifold unitInterval

local notation "Plane" => ℝ × ℝ
local notation "std" => Module.Basis.finTwoProd ℝ
local notation "J°" => Ioo (0 : ℝ) 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
namespace ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  {S : ProperImmersedSurfaceSlice M E} {y : E} (K : S.RadialCoareaKernel y 1)
  [BorelSpace M]

local notation "J" => Ioo (1 : ℝ) 2
local notation "rad" => fun x : M ↦ ‖S.position x-y‖
local notation "shell" => (rad) ⁻¹' J
local notation "outer" => S.position ⁻¹' Metric.closedBall y 2

variable [T2Space M]
local notation "work" => radialWork S y
local notation "density" => S.secondFundamentalSq
local notation "κ" => S.radialCurvatureMajorant y K.gradient
local notation "energy" => ∫ x in (outer), density x ∂S.area

private theorem scale_weight_pos {L : ℝ} {m : ℕ} (hL : 16*((m:ℝ)+1) ≤ L) :
    16 ≤ L := by linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem cost_upper {a g r L : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) (hr : r ∈ J)
    (hL : 16 ≤ L) :
    r * ((Real.sqrt a + r⁻¹) / g + L * (Real.sqrt a / g)) * g ≤
      (1 + L⁻¹) + 4 * L^3 * a := by
  have hp : 0 < L := by linarith
  have hR : 0 < r := zero_lt_one.trans hr.1
  rcases hg.eq_or_lt with h | h
  · rw [← h,mul_zero]
    positivity
  have he : r * ((Real.sqrt a + r⁻¹) / g + L * (Real.sqrt a / g)) * g =
      1 + r * (L+1) * Real.sqrt a := by field_simp; ring
  have hb : r * (L+1) ≤ 4 * L := by
    linarith only [hL,mul_le_mul_of_nonneg_right hr.2.le (show 0 ≤ L+1 by positivity)]
  rw [he]
  calc
    _ ≤ 1 + 4 * L * Real.sqrt a :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _))
    _ ≤ _ := by
      apply le_of_mul_le_mul_right _ hp
      rw [add_mul (1+L⁻¹),add_mul 1 L⁻¹,inv_mul_cancel₀ hp.ne']
      have h := sq_nonneg (1 - 2*L^2*Real.sqrt a)
      nlinarith only [h,congrArg (4*L^4 * ·) (Real.sq_sqrt ha)]

omit [BorelSpace M] [T2Space M] in
private theorem annulus_cost_threshold {m : ℕ} {L : ℝ}
    (hL : 16*((m:ℝ)+1) ≤ L)
    (hm : S.area.real (shell) < Real.pi*(3*(m:ℝ)+1))
    (he : L^3 * (energy) < Real.pi/16) :
    S.area.real (shell) * (1 + L⁻¹) + 4*L^3 * (energy) < 3*Real.pi*((m:ℝ)+1/2) := by
  have hp : 0 < L := by linarith only [scale_weight_pos hL]
  have hmn : 0 ≤ (m:ℝ) := by positivity
  have hb : S.area.real (shell) * L⁻¹ ≤ Real.pi/4 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hp]
    linarith only [hm,mul_le_mul_of_nonneg_left hL Real.pi_pos.le,
      mul_nonneg Real.pi_pos.le hmn,Real.pi_pos]
  linarith only [hm,he,hb,Real.pi_pos]

private noncomputable def edgeCost (K : S.RadialCoareaKernel y 1) (L : ℝ) (x : M) : ℝ :=
  S.radialCurvatureMajorant y K.gradient x + L * radialError K x

omit [BorelSpace M] [T2Space M] in
private theorem edgeCost_nonneg {L : ℝ} (hL : 0 ≤ L) (x) : 0 ≤ edgeCost K L x :=
  add_nonneg (S.radialCurvatureMajorant_nonneg y _ x)
    (mul_nonneg hL (div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))

omit [T2Space M] in
private theorem measurable_edgeCost (L : ℝ) : Measurable (edgeCost K L) :=
  (S.measurable_radialCurvatureMajorant y K.continuous_gradient).add
    (measurable_const.mul (measurable_radialError K))

private theorem shell_cost_upper {L : ℝ} (hL : 16 ≤ L) :
    let f := fun x ↦ (rad) x * edgeCost K L x * ‖K.gradient x‖
    IntegrableOn f (shell) S.area ∧
      (∫ x in (shell), f x ∂S.area) ≤
        S.area.real (shell) * (1 + L⁻¹) + 4*L^3 * (energy) := by
  intro f
  let := S.area_compact_finite
  have hp : 0 < L := by linarith
  have hm : MeasurableSet (shell) :=
    (S.proper.continuous.sub continuous_const).norm.measurable measurableSet_Ioo
  have hc := S.proper.isCompact_preimage (isCompact_closedBall y 2)
  have hsub := shell_subset_outer (S := S) (y := y)
  have h0 : IntegrableOn (fun _ ↦ 1+L⁻¹) (shell) S.area :=
    integrableOn_const (ne_top_of_le_ne_top hc.measure_lt_top.ne (measure_mono hsub))
  have hA : IntegrableOn density (outer) S.area :=
    S.continuous_secondFundamentalSq.continuousOn.integrableOn_compact hc
  have hg : IntegrableOn (fun x ↦ 4*L^3 * density x) (shell) S.area :=
    (hA.mono_set hsub).const_mul _
  have hf : Measurable f := ((S.proper.continuous.sub continuous_const).norm.measurable.mul
    (measurable_edgeCost K L)).mul K.continuous_gradient.norm.measurable
  have hpos (x) : 0 ≤ f x :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (edgeCost_nonneg K hp.le x)) (norm_nonneg _)
  have hle : ∀ᵐ x ∂S.area.restrict (shell), f x ≤ 1+L⁻¹ + 4*L^3 * density x := by
    filter_upwards [ae_restrict_mem hm] with x hx
    exact cost_upper (S.secondFundamentalSq_nonneg x) (norm_nonneg _) hx hL
  have hi : IntegrableOn f (shell) S.area := by
    apply (h0.add hg).mono' hf.aestronglyMeasurable
    filter_upwards [hle] with x hx
    rwa [Real.norm_of_nonneg (hpos x)]
  refine ⟨hi, (integral_mono_ae hi (h0.add hg) hle).trans ?_⟩
  rw [integral_add' h0 hg,setIntegral_const,smul_eq_mul,integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hA (Eventually.of_forall S.secondFundamentalSq_nonneg)
      (Eventually.of_forall fun _ ↦ @hsub _)) (by positivity))

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
