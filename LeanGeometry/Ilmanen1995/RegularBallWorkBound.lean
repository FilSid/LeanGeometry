module

public import LeanGeometry.Ilmanen1995.RegularBallFluxIdentity
public import LeanGeometry.Ilmanen1995.AnnularBoundaryCost
public import LeanGeometry.Ilmanen1995.SmallBoundaryCostSelection
import all LeanGeometry.Ilmanen1995.RegularBallFluxIdentity
import all LeanGeometry.Ilmanen1995.RegularBallEulerFlux
import all LeanGeometry.Ilmanen1995.RegularBallSignedCurvature
import all LeanGeometry.Ilmanen1995.RegularBallBoundaryComponents
import all LeanGeometry.Ilmanen1995.MaterialSphereFlux
import all LeanGeometry.Ilmanen1995.ExteriorShellCoarea
import all LeanGeometry.Ilmanen1995.AnnularBoundaryCost
import all LeanGeometry.Ilmanen1995.SmallBoundaryCostSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Interior work bounds and integrality of the Euler characteristic -/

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
variable {r : ℝ}
local notation "cut" => S.position ⁻¹' Metric.closedBall y r
local notation "sph" => S.position ⁻¹' Metric.sphere y r
local notation "partEnergy" => ∫ x in (cut), density x ∂S.area

omit [T2Space M] [BorelSpace M] in
private theorem radialWork_lower {L : ℝ} (hL : 0 < L) {x : M} (hx : x ∈ (outer)) :
    (2-L⁻¹) - (2*L) * density x ≤ work x := by
  have hnorm : ‖S.position x-y‖ ≤ 2 := (dist_eq_norm _ _).symm.trans_le hx
  have hh := (neg_le_abs (⟪S.meanCurvature x,S.position x-y⟫_ℝ)).trans
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)))
  obtain ⟨i,hi⟩ := S.cover x
  have ha : ‖S.meanCurvature x‖ ^ 2 ≤ 2 * density x := by
    rw [S.secondFundamentalSq_eq_chart hi]
    exact S.norm_meanCurvature_sq_le_two_chartSecondFundamentalSq hi
  have hy : ‖S.meanCurvature x‖ * 2 ≤ L * ‖S.meanCurvature x‖ ^ 2 + L⁻¹ := by
    apply le_of_mul_le_mul_left _ hL
    rw [mul_add,mul_inv_cancel₀ hL.ne']
    nlinarith only [sq_nonneg (L * ‖S.meanCurvature x‖ - 1)]
  unfold radialWork
  linarith only [hh,hy,mul_le_mul_of_nonneg_left ha hL.le]

private theorem radialWork_integral_lower {L : ℝ} (hL : 0 < L) (hr : r ≤ 2) :
    S.area.real (cut) * (2-L⁻¹) - 2*L * (partEnergy) ≤ ballFlux S y r := by
  let := S.area_compact_finite
  have hc : IsCompact (cut) := S.proper.isCompact_preimage (isCompact_closedBall y r)
  have hA : IntegrableOn density (cut) S.area :=
    S.continuous_secondFundamentalSq.continuousOn.integrableOn_compact hc
  have hC : IntegrableOn (fun _ ↦ 2-L⁻¹) (cut) S.area := integrableOn_const hc.measure_lt_top.ne
  have hB : IntegrableOn work (cut) S.area :=
    continuous_radialWork.continuousOn.integrableOn_compact hc
  rw [← smul_eq_mul,← setIntegral_const,← integral_const_mul,← integral_sub hC (hA.const_mul _)]
  apply integral_mono_ae (hC.sub (hA.const_mul _)) hB
  filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
  exact radialWork_lower hL (Metric.closedBall_subset_closedBall hr hx)

private theorem part_energy_le (hr : r ≤ 2) : (partEnergy) ≤ (energy) := by
  let := S.area_compact_finite
  have hc : IsCompact (outer) := S.proper.isCompact_preimage (isCompact_closedBall y 2)
  have h : (cut) ⊆ (outer) := preimage_mono (Metric.closedBall_subset_closedBall hr)
  exact setIntegral_mono_set (S.continuous_secondFundamentalSq.continuousOn.integrableOn_compact hc)
    (Eventually.of_forall S.secondFundamentalSq_nonneg) (Eventually.of_forall fun _ ↦ @h _)

private theorem small_energy_work {v L r a b : ℝ} {m : ℕ} (hL : 16*((m:ℝ)+1) ≤ L)
    (hr : r ∈ J) (hv : 0 ≤ v) (he : L^3*v < Real.pi/16)
    (ha : Real.pi * ((m:ℝ)-1/4) * r^2 ≤ a)
    (hb : a * (2-L⁻¹) - 2*L*v ≤ b) :
    v < Real.pi/2 ∧ (2*Real.pi*(m:ℝ) - Real.pi) * r^2 < b := by
  have h16 := scale_weight_pos hL
  have hp : 0 < L := by linarith
  have hr2 : 1 ≤ r^2 := one_le_pow₀ hr.1.le
  have hlt : L * v < Real.pi/16 :=
    (mul_le_mul_of_nonneg_right
      (show L ≤ L^3 by
        simpa using pow_le_pow_right₀ (show 1 ≤ L by linarith) (show 1 ≤ (3:ℕ) by decide)) hv).trans_lt he
  have hvl : v < Real.pi/2 := by
    linarith only [mul_le_mul_of_nonneg_right h16 hv,hlt,hv,Real.pi_pos]
  have hp' : 0 ≤ 2-L⁻¹ := sub_nonneg.mpr
    ((inv_le_one_of_one_le₀ (show 1 ≤ L by linarith)).trans (by norm_num))
  have hlb : Real.pi * ((m:ℝ)-1/4) * L⁻¹ ≤ Real.pi/4 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hL Real.pi_pos.le,Real.pi_pos,
      mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) m)]
  exact ⟨hvl, by linarith only [hb,mul_le_mul_of_nonneg_right ha hp',
    mul_le_mul_of_nonneg_right hlb (sq_nonneg r),hlt,
    mul_le_mul_of_nonneg_left hr2 Real.pi_pos.le,Real.pi_pos]⟩

private theorem lower_chi_of_flux {v r a b : ℝ} {m : ℕ} {χ : ℤ}
    (hr : r ∈ J) (hv : v < Real.pi/2) (he : a < Real.pi/8)
    (hl : (2*Real.pi*(m:ℝ) - Real.pi) * r^2 < r*b)
    (hu : b/r ≤ 2*Real.pi*(χ:ℝ) + v/2 + a) : (m:ℤ) ≤ χ := by
  have hp : 0 < r := zero_lt_one.trans hr.1
  have h₀ : 2*Real.pi*(m:ℝ) - Real.pi < b/r := by
    rw [lt_div_iff₀ hp]
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [hl]
  by_contra! h
  have h' : (χ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show χ+1 ≤ (m:ℤ) by omega)
  linarith only [h₀,hv,he,hu,mul_le_mul_of_nonneg_left h' Real.pi_pos.le,Real.pi_pos]

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
