module

public import LeanGeometry.Ilmanen1995.RegularBallFluxIdentity
public import LeanGeometry.Ilmanen1995.AnnularBoundaryCost
import all LeanGeometry.Ilmanen1995.RegularBallFluxIdentity
import all LeanGeometry.Ilmanen1995.RegularBallEulerFlux
import all LeanGeometry.Ilmanen1995.RegularBallSignedCurvature
import all LeanGeometry.Ilmanen1995.RegularBallBoundaryComponents
import all LeanGeometry.Ilmanen1995.MaterialSphereFlux
import all LeanGeometry.Ilmanen1995.ExteriorShellCoarea
import all LeanGeometry.Ilmanen1995.AnnularBoundaryCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # One radius with both curvature costs small -/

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

private theorem exists_level_weighted_lt {P : ℝ → Prop} (hP : ∀ᵐ r ∂volume.restrict J, P r)
    {f : ℝ → ℝ} {a : ℝ} (hi : IntegrableOn (fun r ↦ r * f r) J)
    (he : (∫ r in J, r * f r) < 3*a) :
    ∃ r ∈ J, P r ∧ f r < 2*a := by
  by_contra! hn
  have hle : ∀ᵐ r ∂volume.restrict J, r * (2*a) ≤ r * f r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,hP] with r hr hp
    exact mul_le_mul_of_nonneg_left (hn r hr hp) (zero_le_one.trans hr.1.le)
  have hj : IntegrableOn (fun r : ℝ ↦ r * (2*a)) J :=
    (continuous_id.mul continuous_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hh := (integral_mono_ae hj hi hle).trans_lt he
  rw [integral_mul_const,setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le
    (by norm_num : (1:ℝ) ≤ 2),integral_id] at hh
  linarith

omit [T2Space M] in
private theorem split_weighted_cost {m : ℕ} {L r : ℝ} (hL : 16*((m:ℝ)+1) ≤ L)
    (hr : r ∈ J)
    (hi : Integrable (fun x ↦ (rad) x * edgeCost K L x) (K.exteriorSlice r))
    (hc : (∫ x, edgeCost K L x ∂K.exteriorSlice r) < 2*(Real.pi*((m:ℝ)+1/2))) :
    Integrable κ (K.exteriorSlice r) ∧ Integrable (radialError K) (K.exteriorSlice r) ∧
    (∫ x, κ x ∂K.exteriorSlice r) < 2*Real.pi*((m:ℝ)+1/2) ∧
    (∫ x, radialError K x ∂K.exteriorSlice r) < Real.pi/8 := by
  have hp : 0 < L := by linarith [scale_weight_pos hL]
  have hR := zero_lt_one.trans hr.1
  have hi' : Integrable (edgeCost K L) (K.exteriorSlice r) := by
    apply (hi.div_const r).congr
    filter_upwards [exterior_radial_ae K r] with x hx
    rw [hx,mul_div_cancel_left₀ _ hR.ne']
  have hA := S.radialCurvatureMajorant_nonneg y K.gradient
  have hB (x) : 0 ≤ radialError K x := div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hX : Integrable κ (K.exteriorSlice r) := by
    apply hi'.mono' (S.measurable_radialCurvatureMajorant y K.continuous_gradient).aestronglyMeasurable
    exact Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (hA x)).trans_le
      (le_add_of_nonneg_right (mul_nonneg hp.le (hB x)))
  have hY : Integrable (radialError K) (K.exteriorSlice r) := by
    apply ((hi'.sub hX).div_const L).congr
    filter_upwards with x
    simp [edgeCost, hp.ne']
  change (∫ x, κ x + L * radialError K x ∂K.exteriorSlice r) < _ at hc
  rw [integral_add hX (hY.const_mul L),integral_const_mul] at hc
  have ha := integral_nonneg (μ := K.exteriorSlice r) (f := κ) (fun x ↦ hA x)
  have hb := integral_nonneg (μ := K.exteriorSlice r) (f := radialError K) (fun x ↦ hB x)
  refine ⟨hX,hY,?_,?_⟩
  · linarith only [hc,mul_nonneg hp.le hb]
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [hc,ha,Real.pi_pos,mul_le_mul_of_nonneg_right hL Real.pi_pos.le]

private theorem good_boundary_cost {m : ℕ} {L : ℝ} (hL : 16*((m:ℝ)+1) ≤ L)
    (hm : S.area.real (shell) < Real.pi*(3*(m:ℝ)+1))
    (he : L^3 * (energy) < Real.pi/16)
    {P : ℝ → Prop} (hP : ∀ᵐ r ∂volume.restrict J, P r) :
    ∃ r ∈ J, P r ∧
    Integrable κ (K.exteriorSlice r) ∧ Integrable (radialError K) (K.exteriorSlice r) ∧
    (∫ x, κ x ∂K.exteriorSlice r) < 2*Real.pi*((m:ℝ)+1/2) ∧
    (∫ x, radialError K x ∂K.exteriorSlice r) < Real.pi/8 := by
  have hp : 0 ≤ L := by linarith [scale_weight_pos hL]
  have hv := shell_cost_upper K (scale_weight_pos hL)
  let W (x) := (rad) x * edgeCost K L x
  have hW : Measurable W := (S.proper.continuous.sub continuous_const).norm.measurable.mul
    (measurable_edgeCost K L)
  have hW0 (x) : 0 ≤ W x := mul_nonneg (norm_nonneg _) (edgeCost_nonneg K hp x)
  obtain ⟨hI,hg,hE⟩ := shell_integral K W hW hW0 hv.1
  have hWeq : (fun r ↦ ∫ x, W x ∂K.exteriorSlice r) =
      fun r ↦ r * ∫ x, edgeCost K L x ∂K.exteriorSlice r :=
    funext fun r ↦ shell_integral_radial_mul_ae K id (edgeCost K L) r
  have hbound := (hE.trans_le hv.2).trans_lt (annulus_cost_threshold hL hm he)
  rw [hWeq] at hg
  change (∫ r in J, (fun r ↦ ∫ x, W x ∂K.exteriorSlice r) r) < _ at hbound
  rw [hWeq,mul_assoc 3] at hbound
  obtain ⟨r,hr,⟨hpr,hI'⟩,hc⟩ := exists_level_weighted_lt (hP.and hI) hg hbound
  exact ⟨r,hr,hpr,split_weighted_cost K hL hr hI' hc⟩

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
