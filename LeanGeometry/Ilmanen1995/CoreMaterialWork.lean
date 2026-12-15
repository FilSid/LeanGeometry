module

public import LeanGeometry.Ilmanen1995.SeparatedBoundaryCost
public import LeanGeometry.Ilmanen1995.OpenMaterialMassRatio
public import LeanGeometry.Ilmanen1995.RegularBallWorkBound
import all LeanGeometry.Ilmanen1995.RegularBallFluxIdentity
import all LeanGeometry.Ilmanen1995.RegularBallWorkBound
import all LeanGeometry.Ilmanen1995.AnnularBoundaryCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Lower flux for a portion containing the core of a cut -/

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

local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
variable [SecondCountableTopology M] [IsManifold IP ∞ M] [MeasurableSpace E] [BorelSpace E]

variable {s L : ℝ} {m : ℕ} {A U : Set M}

private theorem core_ratio_algebra {v w a b : ℝ}
    (hL : 16*((m:ℝ)+1) ≤ L) (hr : 0 < r) (hv : 0 ≤ v) (he : L^3*v < Real.pi/16)
    (hw : w ≤ 2*v) (ha : Real.pi*((m:ℝ)-1/8) ≤ a)
    (hu : (1-L⁻¹)*a ≤ b/r^2 + w/(16*L⁻¹)) :
    Real.pi*((m:ℝ)-1/4)*r^2 ≤ b := by
  have h16 := scale_weight_pos hL
  have hp : 0 < L := by linarith
  have h₀ : 0 ≤ 1-L⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
  have h₁ : L*v < Real.pi/16 :=
    (mul_le_mul_of_nonneg_right
      (show L ≤ L^3 by
        simpa using pow_le_pow_right₀ (show 1 ≤ L by linarith) (show 1 ≤ (3:ℕ) by decide)) hv).trans_lt he
  have h₂ : w/(16*L⁻¹) ≤ Real.pi/64 := by
    field_simp
    linarith only [h₁,mul_le_mul_of_nonneg_left hw hp.le,Real.pi_pos]
  have h₃ : L⁻¹ * (Real.pi*((m:ℝ)-1/8)) ≤ Real.pi/16 := by
    rw [← div_eq_inv_mul,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hL Real.pi_pos.le, Real.pi_pos]
  apply (le_div_iff₀ (sq_pos_of_pos hr)).mp
  linarith only [h₂,h₃,hu,mul_le_mul_of_nonneg_left ha h₀,Real.pi_pos]

omit [SecondCountableTopology M] [IsManifold IP ∞ M] [MeasurableSpace E] [BorelSpace E] in
private theorem small_mean_energy_on_part (ha : MeasurableSet A) (hb : A ⊆ (outer)) :
    (∫ x in A, ‖S.meanCurvature x‖^2 ∂S.area) ≤ 2*(energy) := by
  let := S.area_compact_finite
  have hc := S.proper.isCompact_preimage (isCompact_closedBall y 2)
  have hi := S.continuous_secondFundamentalSq.continuousOn.integrableOn_compact
    (μ := S.area) hc
  rw [← integral_const_mul]
  apply le_trans _ (setIntegral_mono_set (hi.const_mul 2)
    (Eventually.of_forall fun x ↦ mul_nonneg (by norm_num) (S.secondFundamentalSq_nonneg x))
    (Eventually.of_forall hb))
  apply setIntegral_mono_on
    (((S.continuous_meanCurvature.norm.pow 2).continuousOn.integrableOn_compact hc).mono_set hb)
    (IntegrableOn.mono_set (hi.const_mul 2) hb) ha
  intro x _
  obtain ⟨i,hx⟩ := S.cover x
  rw [S.secondFundamentalSq_eq_chart hx]
  exact S.norm_meanCurvature_sq_le_two_chartSecondFundamentalSq hx

private theorem large_part_area (hr : r ∈ J) (hs : s ∈ Ioc (0:ℝ) 1)
    (hL : 16*((m:ℝ)+1) ≤ L) (he : L^3*(energy) < Real.pi/16)
    (ha : Real.pi*((m:ℝ)-1/8)*s^2 ≤ S.area.real (S.position ⁻¹' Metric.ball y s))
    (ho : IsOpen U) (hc : IsCompact (U ∩ (cut))) (hu : S.position ⁻¹' Metric.ball y s ⊆ U) :
    Real.pi*((m:ℝ)-1/4)*r^2 ≤ S.area.real (U ∩ (cut)) := by
  let := S.area_compact_finite
  have h16 := scale_weight_pos hL
  have hp : 0 < L := by linarith
  have hb : 0 ≤ (energy) := integral_nonneg S.secondFundamentalSq_nonneg
  have hi : U ∩ S.position ⁻¹' Metric.ball y r ⊆ U ∩ (cut) :=
    inter_subset_inter_right _ (preimage_mono Metric.ball_subset_closedBall)
  have hj : U ∩ (cut) ⊆ (outer) :=
    inter_subset_right.trans (preimage_mono (Metric.closedBall_subset_closedBall hr.2.le))
  have hw := small_mean_energy_on_part
    (ho.inter (Metric.isOpen_ball.preimage S.proper.continuous)).measurableSet (hi.trans hj)
  have hr' := zero_lt_one.trans hr.1
  have h := mass_ratio_on_open ho hc hs.1 (hs.2.trans hr.1.le)
    (inv_pos.mpr hp) (inv_le_one_of_one_le₀ (by linarith))
  simp only [inter_eq_self_of_subset_right hu] at h
  exact (core_ratio_algebra hL hr' hb he hw ((le_div_iff₀ (sq_pos_of_pos hs.1)).mpr ha)
    h).trans (measureReal_mono hi hc.measure_lt_top.ne)

private theorem large_part_work (hr : r ∈ J) (hs : s ∈ Ioc (0:ℝ) 1)
    (hL : 16*((m:ℝ)+1) ≤ L) (he : L^3*(energy) < Real.pi/16)
    (ha : Real.pi*((m:ℝ)-1/8)*s^2 ≤ S.area.real (S.position ⁻¹' Metric.ball y s))
    (ho : IsOpen U) (hc : IsCompact A) (hA : A = U ∩ (cut))
    (hu : S.position ⁻¹' Metric.ball y s ⊆ U) :
    (2*Real.pi*(m:ℝ)-Real.pi)*r^2 < ∫ x in A, work x ∂S.area := by
  let := S.area_compact_finite
  have hp : 0 < L := by linarith only [scale_weight_pos hL]
  have harea := large_part_area hr hs hL he ha ho (hA ▸ hc) hu
  rw [← hA] at harea
  have hsub : A ⊆ (outer) := hA.subset.trans
    (inter_subset_right.trans (preimage_mono (Metric.closedBall_subset_closedBall hr.2.le)))
  have h₀ : IntegrableOn density (outer) S.area :=
    S.continuous_secondFundamentalSq.continuousOn.integrableOn_compact
      (S.proper.isCompact_preimage (isCompact_closedBall _ _))
  have h₁ : 0 ≤ ∫ x in A, density x ∂S.area := integral_nonneg S.secondFundamentalSq_nonneg
  have h₂ := setIntegral_mono_set h₀ (Eventually.of_forall S.secondFundamentalSq_nonneg)
    (Eventually.of_forall hsub)
  have h₃ := (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ L^3 by positivity)).trans_lt he
  refine (small_energy_work hL hr h₁ h₃ harea ?_).2
  have hi : IntegrableOn (fun _ ↦ 2-L⁻¹) A S.area := integrableOn_const hc.measure_lt_top.ne
  rw [← smul_eq_mul,← setIntegral_const,← integral_const_mul,← integral_sub hi
    ((h₀.mono_set hsub).const_mul _)]
  exact setIntegral_mono_on (hi.sub ((h₀.mono_set hsub).const_mul _))
    (continuous_radialWork.continuousOn.integrableOn_compact hc) hc.measurableSet
    (fun _ hx ↦ radialWork_lower hp (hsub hx))

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
