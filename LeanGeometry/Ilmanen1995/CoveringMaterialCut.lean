module

public import LeanGeometry.Ilmanen1995.MaterialCutMass
public import LeanGeometry.Ilmanen1995.CurvatureSliceZoomTransport
public import LeanGeometry.Ilmanen1995.AnnularCoreCut
import all LeanGeometry.Ilmanen1995.AnnularCoreCut
import all LeanGeometry.Ilmanen1995.ScaledRegularCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Covering of all cut components by inner balls with enough area -/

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

/-- A regular cut with exact topology and a simultaneous covering property.
Every inner ball whose material area clears the stated threshold reaches
all components of the cut. -/
@[expose] public def IsCoveringMaterialCut (a r : ℝ) (m : ℕ) : Prop :=
  r ∈ Ioo a (a*2) ∧
  (∀ j x, x ∈ (S.charts j).source → ‖S.position x-y‖ ^ 2 = r ^ 2 →
    fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (S.charts j x) ≠ 0) ∧
  HasMaterialCutTopology (S.position ⁻¹' Metric.closedBall y r)
    (S.position ⁻¹' Metric.sphere y r) m ∧
  ∀ s ∈ Ioc (0:ℝ) a, Real.pi*((m:ℝ)-1/8)*s^2 ≤
    (surfaceVarifoldMass S.varifold).real (Metric.ball y s) →
    CoversMaterialComponents (S.position ⁻¹' Metric.ball y s)
      (S.position ⁻¹' Metric.closedBall y r)

include ha in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BorelSpace M] in
private theorem zoom_core_ball (t : ℝ) :
    (Z).position ⁻¹' Metric.ball 0 t = S.position ⁻¹' Metric.ball y (a*t) := by
  ext x
  change dist (a⁻¹ • (S.position x-y)) 0 < t ↔ dist (S.position x) y < a*t
  rw [dist_zero_right,dist_eq_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
    inv_mul_lt_iff₀ ha]

variable [T2Space M] [Nonempty M] [SecondCountableTopology M] [IsManifold IP ∞ M]

include ha in
private theorem scaled_covering_cut (hS : ContMDiff IP 𝓘(ℝ, E) ∞ S.position)
    {m : ℕ} {L : ℝ} (hL : 16 * ((m:ℝ)+1) ≤ L)
    (hE : L^3 * S.curvatureEnergyMeasure.real (Metric.closedBall y (a*2)) < Real.pi/16)
    (hU : (surfaceVarifoldMass S.varifold).real (Metric.closedBall y (a*2)) <
      Real.pi * (4*(m:ℝ)+1/2) * a^2)
    (hA : ∀ t ∈ Icc (1:ℝ) 2, Real.pi*((m:ℝ)-1/4)*(a*t)^2 <
      (surfaceVarifoldMass S.varifold).real (Metric.ball y (a*t))) :
    ∃ r, S.IsCoveringMaterialCut y a r m := by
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
  obtain ⟨r,hr,hReg,hTop,hcore⟩ := exists_core_cut hZ h3 hL
    (S.scaled_annulus_upper y ha hU hA) hE hA'
  rw [S.zoom_closed y ha, S.zoom_sphere y ha] at hTop
  refine ⟨a*r,⟨lt_mul_of_one_lt_right ha hr.1,mul_lt_mul_of_pos_left hr.2 ha⟩,
    S.zoom_regular y ha hReg,hTop,?_⟩
  intro s hs hmass
  have hsa : s / a ∈ Ioc (0:ℝ) 1 := ⟨div_pos hs.1 ha,(div_le_one ha).mpr hs.2⟩
  have hh : Real.pi*((m:ℝ)-1/8)*(s/a)^2 ≤ (Z).area.real ((Z).position ⁻¹' Metric.ball 0 (s/a)) := by
    rw [S.zoom_area y ha,mul_div_cancel₀ _ ha.ne',inv_pow,inv_mul_eq_div,div_pow,
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hmass (sq_nonneg _)
  have h := hcore _ hsa hh
  rwa [S.zoom_core_ball y ha,mul_div_cancel₀ _ ha.ne',S.zoom_closed y ha] at h

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
