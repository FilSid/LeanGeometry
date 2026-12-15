module

public import LeanGeometry.Ilmanen1995.MaterialCutMass
public import LeanGeometry.Ilmanen1995.CurvatureSliceZoomTransport
public import LeanGeometry.Ilmanen1995.CoveringMaterialCut
public import LeanGeometry.Ilmanen1995.SlicewiseIntegralBlowup
import all LeanGeometry.Ilmanen1995.MaterialCutMass
import all LeanGeometry.Ilmanen1995.CoveringMaterialCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Order.Filter.Curry

/-! # Covering cuts and eventual coverage by every smaller ball -/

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
  [T2Space M] [Nonempty M] [SecondCountableTopology M] [IsManifold IP ∞ M]

variable {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular] {y : E}
    {m : ℕ} {L : ℝ}

local notation "ν" => surfaceVarifoldMass W

omit [T2Space M] [Nonempty M] [SecondCountableTopology M] [IsManifold IP ∞ M] in
private theorem core_mass_eventually [W.Regular]
    (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W)
    (hm : 0 < m)
    (hd : Tendsto (fun r ↦ (ν).real (Metric.ball y r) / (Real.pi*r^2)) (𝓝[>] 0) (𝓝 (m:ℝ))) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ s ∈ Ioc (0:ℝ) a, ∀ᶠ i in atTop,
      Real.pi*((m:ℝ)-1/8)*s^2 ≤ (surfaceVarifoldMass (S i).varifold).real (Metric.ball y s) := by
  let := isFiniteMeasureOnCompacts_surfaceVarifoldMass W
  let : ∀ i, IsFiniteMeasureOnCompacts (S i).varifold :=
    fun i ↦ (S i).isFiniteMeasureOnCompacts_varifold
  let : ∀ i, IsFiniteMeasureOnCompacts (surfaceVarifoldMass (S i).varifold) :=
    fun i ↦ isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
  have hl := eventually_curry_iff.mp (MaterialCutMass.scaled_lower hV.surfaceVarifoldMass hd
    (s := 1) (c := Real.pi*((m:ℝ)-1/8)) zero_lt_one
    (mul_nonneg Real.pi_nonneg (by linarith)) (by linarith [Real.pi_pos]))
  obtain ⟨t,ht,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hl
  filter_upwards [Ioo_mem_nhdsGT ht] with a ha
  intro s hs
  have hh := hsub (show s ∈ Ioo 0 t from ⟨hs.1,hs.2.trans_lt ha.2⟩)
  filter_upwards [hh] with i hi
  simpa only [mul_one] using hi.le

/-- For every sufficiently small fixed scale there is a regular cut on
each sufficiently late approximation. Every sequence of such cuts is
reached by every smaller ball on a tail depending on that smaller ball. -/
public theorem covering_cuts_of_vague_density [W.Regular]
    (hS : ∀ i, ContMDiff IP 𝓘(ℝ, E) ∞ (S i).position)
    (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W)
    (hΛ : VagueMeasureTendsto (fun i ↦ (S i).curvatureEnergyMeasure) atTop Λ)
    (hm : 0 < m)
    (hd : Tendsto (fun r ↦ (ν).real (Metric.ball y r) / (Real.pi*r^2)) (𝓝[>] 0) (𝓝 (m:ℝ)))
    (hL : 16*((m:ℝ)+1) ≤ L)
    (he : Λ {y} < ENNReal.ofReal (Real.pi / 16 / L^3)) :
    ∀ᶠ a : ℝ in 𝓝[>] 0,
      (∀ᶠ i in atTop, ∃ r, (S i).IsCoveringMaterialCut y a r m) ∧
      ∀ s ∈ Ioc (0:ℝ) a, ∀ᶠ i in atTop, ∀ r, (S i).IsCoveringMaterialCut y a r m →
        CoversMaterialComponents ((S i).position ⁻¹' Metric.ball y s)
          ((S i).position ⁻¹' Metric.closedBall y r) := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
  have hp : 0 < L := by linarith
  let := isFiniteMeasureOnCompacts_surfaceVarifoldMass W
  let : ∀ i, IsFiniteMeasureOnCompacts (surfaceVarifoldMass (S i).varifold) := fun i ↦ by
    let := (S i).isFiniteMeasureOnCompacts_varifold
    exact isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  let : ∀ i, IsFiniteMeasureOnCompacts (S i).curvatureEnergyMeasure :=
    fun i ↦ (S i).isFiniteMeasureOnCompacts_curvatureEnergyMeasure
  have hl := MaterialCutMass.uniform_lower hV.surfaceVarifoldMass hd
    (α := (m:ℝ)-1/4) (by linarith) (by linarith)
    (isCompact_Icc (a := (1:ℝ)) (b := 2)) (fun _ hu ↦ zero_lt_one.trans_le hu.1)
  have hu := MaterialCutMass.scaled_upper hV.surfaceVarifoldMass hd
    (s := 2) (c := Real.pi * (4*(m:ℝ)+1/2)) (by norm_num) (by linarith [Real.pi_pos])
  obtain ⟨d,hd',b,hb,_,hbd⟩ := exists_closedBall_joint_slack_of_singleton_lt hΛ y he
  have hsmall : ∀ᶠ a : ℝ in 𝓝[>] 0, a*2 < d := by
    filter_upwards [(eventually_lt_nhds (half_pos hd')).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))] with a ha
    linarith
  filter_upwards [self_mem_nhdsWithin,hsmall,eventually_curry_iff.mp hl,
    eventually_curry_iff.mp hu,core_mass_eventually hV hm hd] with a ha hsa hla hua hma
  refine ⟨?_,fun s hs ↦ ?_⟩
  · filter_upwards [hbd,hla,hua] with i hei hli hui
    have hA := (measure_mono (Metric.closedBall_subset_closedBall hsa.le)).trans_lt (hei.trans hb)
    have hE : L^3 * (S i).curvatureEnergyMeasure.real (Metric.closedBall y (a*2)) < Real.pi/16 := by
      rw [mul_comm,← lt_div_iff₀ (by positivity : 0 < L^3)]
      exact (ENNReal.lt_ofReal_iff_toReal_lt (ne_top_of_lt hA)).mp hA
    exact (S i).scaled_covering_cut y ha (hS i) hL hE hui hli
  filter_upwards [hma s hs] with i hi
  exact fun r hr ↦ hr.2.2.2 _ hs hi

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
