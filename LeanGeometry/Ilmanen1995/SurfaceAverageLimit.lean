module

public import LeanGeometry.Ilmanen1995.FrozenChartVariation
import all LeanGeometry.Ilmanen1995.SurfaceSmoothingProfiles
import all LeanGeometry.Ilmanen1995.FrozenChartMetric
import all LeanGeometry.Ilmanen1995.FrozenSurfaceKernel
import all LeanGeometry.Ilmanen1995.ScaledSurfaceKernels
import all LeanGeometry.Ilmanen1995.FrozenChartVariation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Normalization and convergence of the frozen averages -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff NNReal Topology

namespace SurfaceSchauder

open MeasureTheory
open scoped InnerProductSpace

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {L : Plane →L[ℝ] E}

open Huisken1990
variable (P : Profiles)
variable {x y : Plane} {R t : ℝ}
variable {U : Set Plane} {u : Plane → ℝ} {B : ℝ}

private noncomputable def Profiles.mass (L : Plane →L[ℝ] E) : ℝ :=
  ∫ z, P.kernel L z

omit [FiniteDimensional ℝ E] in
private theorem Profiles.scaled_mass (L : Plane →L[ℝ] E) (ht : 0 < t) (x : Plane) :
    (∫ y, P.scaledKernel L t x y) = P.mass L := by
  let := planeHaar
  unfold scaledKernel zoom mass
  rw [integral_const_mul,integral_sub_right_eq_self (fun w ↦ P.kernel L (t⁻¹ • w)),
    Measure.integral_comp_inv_smul_of_nonneg _ _ ht.le,Module.finrank_prod,
    Module.finrank_self,smul_eq_mul,← mul_assoc,← mul_pow,inv_mul_cancel₀ ht.ne',one_pow,one_mul]

omit [FiniteDimensional ℝ E] in
private theorem Profiles.mass_pos (hi : Injective L) (hB : 0 < B)
    (hl : ∀ z, ‖z‖ ≤ B * ‖L z‖) : 0 < P.mass L := by
  have hc : Continuous (P.kernel L) := (P.hK.comp (L.contDiff.norm_sq ℝ)).continuous
  have hk : HasCompactSupport (P.kernel L) := by
    apply compact_ball (x := 0) (t := B)
    apply closure_minimal _ Metric.isClosed_closedBall
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun hn ↦ hz (P.zero_outside hB hl z hn).1
  obtain ⟨s,hs,hs'⟩ := P.pos
  obtain ⟨z,hz⟩ := exists_ne (0:Plane)
  have hp := norm_pos_iff.mpr (show L z ≠ 0 from fun h ↦ hz (hi (by rw [h,map_zero])))
  let w := (Real.sqrt s / ‖L z‖) • z
  have hw : ‖L w‖^2 = s := by
    unfold w
    rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne',
      Real.sq_sqrt hs.le]
  let := planeHaar
  exact integral_pos_of_integrable_nonneg_ne_zero hc (hc.integrable_of_hasCompactSupport hk)
    (fun y ↦ P.nonneg _) (x := w) (by unfold kernel; rw [hw]; exact hs'.ne')

omit [FiniteDimensional ℝ E] in
private theorem Profiles.mass_eq_on_ball (hB : 0 < B)
    (hl : ∀ z, ‖z‖ ≤ B*‖L z‖) :
    (∫ z in Metric.closedBall 0 B, P.kernel L z) = P.mass L := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right] at hz
  exact (P.zero_outside hB hl z (lt_of_not_ge hz)).1

private theorem Profiles.mass_lower_near (hi : Injective L) (hB : 0 < B)
    (hl : ∀ z, ‖z‖ ≤ B*‖L z‖) :
    ∃ c > 0, ∀ᶠ M in 𝓝 L, (∀ z, ‖z‖ ≤ B*‖M z‖) → c ≤ P.mass M := by
  have hp := P.mass_pos hi hB hl
  have hh := continuous_parametric_integral_of_continuous
    (P.smooth_kernel (E := E)).continuous (isCompact_closedBall 0 B) (μ := volume)
  refine ⟨P.mass L / 2,half_pos hp,?_⟩
  filter_upwards [hh.continuousAt.eventually (lt_mem_nhds (show P.mass L/2 <
    ∫ z in Metric.closedBall 0 B, P.kernel L z by
      rw [P.mass_eq_on_ball hB hl]; exact half_lt_self hp))] with M hM
  intro h
  rw [← P.mass_eq_on_ball hB h]
  exact le_of_lt hM

omit [FiniteDimensional ℝ E] in
private theorem Profiles.average_limit (hU : IsOpen U) (hu : ContinuousOn u U)
    (hx : x ∈ U) (hi : Injective L) (hB : 0 < B) (hl : ∀ z, ‖z‖ ≤ B*‖L z‖) :
    Tendsto (fun t ↦ P.average L u t x) (𝓝[>] 0) (𝓝 (P.mass L * u x)) := by
  have hp := P.mass_pos hi hB hl
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / 2 / P.mass L := by positivity
  let δ := ε / 2 / P.mass L
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hU.mem_nhds hx)
      ((hu.continuousAt (hU.mem_nhds hx)).preimage_mem_nhds (Metric.ball_mem_nhds _ hδ)))
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr hB)] with t ht
  have ht' := ht.1
  have hs : Metric.closedBall x (B*t) ⊆ Metric.closedBall x r :=
    Metric.closedBall_subset_closedBall (by rw [mul_comm]; exact ((lt_div_iff₀ hB).mp ht.2).le)
  have hs' : Metric.closedBall x (B*t) ⊆ U := fun _ hz ↦ (h (hs hz)).1
  have hm := P.kernel_integrable hU hu hB hl ht' hs'
  have hh := P.support_kernel hB hl ht' x
  have hc : Integrable (P.scaledKernel L t x) :=
    (P.smooth_scaledKernel L t x).continuous.integrable_of_hasCompactSupport
    (compact_ball hh)
  rw [dist_eq_norm,Real.norm_eq_abs,average,← P.scaled_mass L ht' x,← integral_mul_const,
    ← integral_sub hm (hc.mul_const _)]
  refine abs_integral_le_integral_abs.trans_lt ?_
  have hle : ∀ z, |P.scaledKernel L t x z * u z - P.scaledKernel L t x z * u x| ≤
      P.scaledKernel L t x z * δ := by
    intro z
    by_cases hz : P.scaledKernel L t x z = 0
    · simp [hz]
    have hz' := (h (hs (hh (subset_tsupport _ hz)))).2
    have hnn : 0 ≤ P.scaledKernel L t x z := mul_nonneg (sq_nonneg _) (P.nonneg _)
    rw [← mul_sub,abs_mul,abs_of_nonneg hnn]
    apply mul_le_mul_of_nonneg_left _ hnn
    simpa [Real.dist_eq] using (Metric.mem_ball.mp hz').le
  refine (integral_mono (hm.sub (hc.mul_const (u x))).abs (hc.mul_const δ) hle).trans_lt ?_
  rw [integral_mul_const,P.scaled_mass L ht',show δ = ε / 2 / P.mass L from rfl,
    mul_div_cancel₀ _ hp.ne']
  exact half_lt_self hε

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
