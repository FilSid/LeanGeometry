module

public import LeanGeometry.Ilmanen1995.MaterialCutMass
public import LeanGeometry.Ilmanen1995.CurvatureSliceZoomTransport
import all LeanGeometry.Ilmanen1995.MaterialCutMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Transport of the regular cut to its physical radius -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace Manifold unitInterval

local notation "Plane" => ℝ × ℝ
local notation "std" => Module.Basis.finTwoProd ℝ
local notation "J°" => Ioo (0 : ℝ) 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
namespace ProperImmersedSurfaceSlice

local notation "IP" => 𝓘(ℝ, Plane)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [BorelSpace M] [MeasurableSpace E] [BorelSpace E]
  (S : ProperImmersedSurfaceSlice M E) (y : E) {a : ℝ} (ha : 0 < a)
local notation "Z" => S.parabolicZoom y ha
local notation "J" => Ioo (1 : ℝ) 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BorelSpace M] in
private theorem zoom_closed (t : ℝ) :
    (Z).position ⁻¹' Metric.closedBall 0 t = S.position ⁻¹' Metric.closedBall y (a*t) := by
  ext x
  change dist (a⁻¹ • (S.position x-y)) 0 ≤ t ↔ dist (S.position x) y ≤ a*t
  rw [dist_zero_right,dist_eq_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
    inv_mul_le_iff₀ ha]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BorelSpace M] in
private theorem zoom_sphere (t : ℝ) :
    (Z).position ⁻¹' Metric.sphere 0 t = S.position ⁻¹' Metric.sphere y (a*t) := by
  ext x
  change dist (a⁻¹ • (S.position x-y)) 0 = t ↔ dist (S.position x) y = a*t
  rw [dist_zero_right,dist_eq_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
    inv_mul_eq_div,div_eq_iff ha.ne',mul_comm t]

private theorem zoom_area (t : ℝ) :
    (Z).area.real ((Z).position ⁻¹' Metric.ball 0 t) =
      a⁻¹^2 * (surfaceVarifoldMass S.varifold).real (Metric.ball y (a*t)) := by
  rw [S.surfaceVarifoldMass_eq,measureReal_def,measureReal_def,
    Measure.map_apply S.proper.continuous.measurable measurableSet_ball]
  change ((Z).area ((Z).preimageBall t)).toReal = _
  rw [S.materialArea_ball_origin_parabolicZoom y ha,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _)]

private theorem zoom_energy (t : ℝ) :
    (∫ x in (Z).position ⁻¹' Metric.closedBall 0 t, (Z).secondFundamentalSq x ∂(Z).area) =
      S.curvatureEnergyMeasure.real (Metric.closedBall y (a*t)) := by
  have h : (fun z : E ↦ a⁻¹ • (z-y)) ⁻¹' Metric.closedBall 0 t = Metric.closedBall y (a*t) := by
    ext x
    change dist (a⁻¹ • (x-y)) 0 ≤ t ↔ dist x y ≤ a*t
    rw [dist_zero_right,dist_eq_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
      inv_mul_le_iff₀ ha]
  have hg : Measurable (fun z : E ↦ a⁻¹ • (z-y)) :=
    (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  rw [← (Z).curvatureEnergyMeasure_real_apply_of_subset_isCompact measurableSet_closedBall
    Subset.rfl (isCompact_closedBall _ _), S.curvatureEnergyMeasure_parabolicZoom y ha,
    measureReal_def, Measure.map_apply hg measurableSet_closedBall,h]
  rfl

private theorem scaled_area_lower {m : ℕ}
    (hA : ∀ t ∈ Icc (1:ℝ) 2, Real.pi*((m:ℝ)-1/4)*(a*t)^2 <
      (surfaceVarifoldMass S.varifold).real (Metric.ball y (a*t))) (t) (ht : t ∈ Icc (1:ℝ) 2) :
    Real.pi*((m:ℝ)-1/4)*t^2 < (Z).area.real ((Z).position ⁻¹' Metric.ball 0 t) := by
  rw [S.zoom_area y ha,inv_pow,inv_mul_eq_div,lt_div_iff₀ (sq_pos_of_pos ha)]
  exact (by ring : Real.pi*((m:ℝ)-1/4)*t^2 * a^2 = _).trans_lt (hA t ht)

private theorem scaled_annulus_upper {m : ℕ}
    (hU : (surfaceVarifoldMass S.varifold).real (Metric.closedBall y (a*2)) <
      Real.pi * (4*(m:ℝ)+1/2) * a^2)
    (hA : ∀ t ∈ Icc (1:ℝ) 2, Real.pi*((m:ℝ)-1/4)*(a*t)^2 <
      (surfaceVarifoldMass S.varifold).real (Metric.ball y (a*t))) :
    (Z).area.real ((fun x ↦ ‖(Z).position x-0‖) ⁻¹' J) < Real.pi*(3*(m:ℝ)+1) := by
  let := (Z).area_compact_finite
  let := S.isFiniteMeasureOnCompacts_varifold
  let := isFiniteMeasureOnCompacts_surfaceVarifoldMass S.varifold
  let B := fun t ↦ (Z).position ⁻¹' Metric.ball 0 t
  have hb : B 1 ⊆ B 2 := preimage_mono (Metric.ball_subset_ball (by norm_num))
  have hfi : (Z).area (B 2) ≠ ⊤ := ne_top_of_le_ne_top
    (((Z).proper.isCompact_preimage (isCompact_closedBall 0 2)).measure_lt_top.ne)
    (measure_mono (preimage_mono Metric.ball_subset_closedBall))
  have hsub : (fun x ↦ ‖(Z).position x-0‖) ⁻¹' J ⊆ B 2 \ B 1 := by
    intro x hx
    exact ⟨Metric.mem_ball.mpr ((dist_eq_norm _ _).trans_lt hx.2),
      fun h ↦ hx.1.not_gt ((dist_eq_norm _ _).symm.trans_lt (Metric.mem_ball.mp h))⟩
  have hu : (Z).area.real (B 2) < Real.pi*(4*(m:ℝ)+1/2) := by
    unfold B
    rw [S.zoom_area y ha,inv_pow,inv_mul_eq_div,div_lt_iff₀ (sq_pos_of_pos ha)]
    exact (measureReal_mono Metric.ball_subset_closedBall
      (isCompact_closedBall _ _).measure_lt_top.ne).trans_lt hU
  apply (measureReal_mono hsub (ne_top_of_le_ne_top hfi (measure_mono sdiff_subset))).trans_lt
  rw [measureReal_sdiff hb (Metric.isOpen_ball.preimage (Z).proper.continuous).measurableSet hfi]
  have hl : Real.pi*((m:ℝ)-1/4)*1^2 < (Z).area.real (B 1) :=
    S.scaled_area_lower y ha hA 1 (by constructor <;> norm_num)
  linarith only [hl,hu,Real.pi_pos]

omit [FiniteDimensional ℝ E] [BorelSpace M] [MeasurableSpace E] [BorelSpace E] in
private theorem zoom_regular {r : ℝ}
    (hReg : ∀ j x, x ∈ ((Z).charts j).source → ‖(Z).position x - 0‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖(Z).position ((Z).inverse j z)-0‖ ^ 2) ((Z).charts j x) ≠ 0)
    (j x) (hx : x ∈ (S.charts j).source) (he : ‖S.position x-y‖ ^ 2 = (a*r)^2) :
    fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z)-y‖ ^ 2) (S.charts j x) ≠ 0 := by
  have h (p) : ‖(Z).position p - 0‖^2 = a⁻¹^2 * ‖S.position p-y‖^2 := by
    rw [sub_zero]
    change ‖a⁻¹ • (S.position p-y)‖^2 = _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),mul_pow]
  have h' : ‖(Z).position x - 0‖^2 = r^2 := by
    rw [h,he,mul_pow,← mul_assoc,← mul_pow,inv_mul_cancel₀ ha.ne',one_pow,one_mul]
  intro h0
  apply hReg j x hx h'
  change fderiv ℝ (fun z ↦ ‖(Z).position (S.inverse j z)-0‖^2) (S.charts j x) = 0
  simp_rw [h]
  have hd := ((S.smooth j).differentiableOn (by decide)).differentiableAt
    ((S.charts j).open_target.mem_nhds ((S.charts j).map_source hx))
  have hd' : DifferentiableAt ℝ (fun z ↦ ‖S.position (S.inverse j z)-y‖^2) (S.charts j x) :=
    (hd.sub_const y).norm_sq (𝕜 := ℝ)
  rw [fderiv_const_mul hd',h0,smul_zero]

variable [T2Space M] [Nonempty M] [SecondCountableTopology M] [IsManifold IP ∞ M]

include ha in
private theorem scaled_regular_cut (hS : ContMDiff IP 𝓘(ℝ, E) ∞ S.position)
    {m : ℕ} {L : ℝ} (hL : 16 * ((m:ℝ)+1) ≤ L)
    (hE : L^3 * S.curvatureEnergyMeasure.real (Metric.closedBall y (a*2)) < Real.pi/16)
    (hU : (surfaceVarifoldMass S.varifold).real (Metric.closedBall y (a*2)) <
      Real.pi * (4*(m:ℝ)+1/2) * a^2)
    (hA : ∀ t ∈ Icc (1:ℝ) 2, Real.pi*((m:ℝ)-1/4)*(a*t)^2 <
      (surfaceVarifoldMass S.varifold).real (Metric.ball y (a*t))) :
    ∃ r ∈ Ioo a (a*2), (∀ j x, x ∈ (S.charts j).source → ‖S.position x-y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (S.charts j x) ≠ 0) ∧
      HasMaterialCutTopology (S.position ⁻¹' Metric.closedBall y r)
        (S.position ⁻¹' Metric.sphere y r) m := by
  have hZ : ContMDiff IP 𝓘(ℝ, E) ∞ (Z).position := by
    have hg : ContDiff ℝ ∞ (fun z : E ↦ a⁻¹ • (z-y)) :=
      (contDiff_id.sub contDiff_const).const_smul _
    exact hg.contMDiff.comp hS
  have h3 (j) : ContDiffOn ℝ 3 ((Z).position ∘ (Z).inverse j) ((Z).charts j).target := by
    have h := (hZ.comp_contMDiffOn ((Z).chartSmooth j)).contDiffOn
    exact (h.of_le (by simp : (3 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).congr
      (fun _ hz ↦ congrArg (Z).position ((Z).inverse_eq _ hz))
  have he' := S.zoom_energy y ha 2
  rw [← he'] at hE
  have hA' (r : ℝ) (hr : r ∈ J) : Real.pi*((m:ℝ)-1/4)*r^2 ≤
      (Z).area.real ((Z).position ⁻¹' Metric.closedBall 0 r) := by
    let := (Z).area_compact_finite
    exact (S.scaled_area_lower y ha hA r (Ioo_subset_Icc_self hr)).le.trans
      (measureReal_mono (preimage_mono Metric.ball_subset_closedBall)
        ((Z).proper.isCompact_preimage (isCompact_closedBall 0 r)).measure_lt_top.ne)
  obtain ⟨r,hr,hReg,hTop⟩ := exists_regular_cut_of_annular_bounds hZ h3 hL
    (S.scaled_annulus_upper y ha hU hA) hE hA'
  rw [S.zoom_closed y ha, S.zoom_sphere y ha] at hTop
  exact ⟨a*r,⟨lt_mul_of_one_lt_right ha hr.1,mul_lt_mul_of_pos_left hr.2 ha⟩,
    S.zoom_regular y ha hReg,hTop⟩

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
