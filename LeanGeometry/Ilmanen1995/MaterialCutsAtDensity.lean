module

public import LeanGeometry.Ilmanen1995.MaterialCutMass
public import LeanGeometry.Ilmanen1995.CurvatureSliceZoomTransport
public import LeanGeometry.Ilmanen1995.ScaledRegularCut
public import LeanGeometry.Ilmanen1995.SlicewiseIntegralBlowup
import all LeanGeometry.Ilmanen1995.MaterialCutMass
import all LeanGeometry.Ilmanen1995.ScaledRegularCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Order.Filter.Curry

/-! # Regular cuts of approximating surfaces at a limit integer density -/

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

/-- At a positive integer-density point below the atom threshold,
all sufficiently small annuli admit cuts on every sufficiently late
material approximation. The index threshold may depend on the scale,
and the regular radius on the index. No tangent-plane uniqueness or
separation of spatial sheets is required. -/
public theorem regular_cuts_of_vague_density [W.Regular]
    (hS : ∀ i, ContMDiff IP 𝓘(ℝ, E) ∞ (S i).position)
    (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W)
    (hΛ : VagueMeasureTendsto (fun i ↦ (S i).curvatureEnergyMeasure) atTop Λ)
    (hm : 0 < m)
    (hd : Tendsto (fun r ↦ (ν).real (Metric.ball y r) / (Real.pi*r^2)) (𝓝[>] 0) (𝓝 (m:ℝ)))
    (hL : 16*((m:ℝ)+1) ≤ L)
    (he : Λ {y} < ENNReal.ofReal (Real.pi / 16 / L^3)) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop, ∃ r ∈ Ioo a (a*2),
      (∀ j x, x ∈ ((S i).charts j).source → ‖(S i).position x-y‖ ^ 2 = r ^ 2 →
        fderiv ℝ (fun z ↦ ‖(S i).position ((S i).inverse j z) - y‖ ^ 2) ((S i).charts j x) ≠ 0) ∧
      HasMaterialCutTopology ((S i).position ⁻¹' Metric.closedBall y r)
        ((S i).position ⁻¹' Metric.sphere y r) m := by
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
    eventually_curry_iff.mp hu] with a ha hsa hla hua
  filter_upwards [hbd,hla,hua] with i hei hli hui
  have hA := (measure_mono (Metric.closedBall_subset_closedBall hsa.le)).trans_lt (hei.trans hb)
  have hE : L^3 * (S i).curvatureEnergyMeasure.real (Metric.closedBall y (a*2)) < Real.pi/16 := by
    rw [mul_comm,← lt_div_iff₀ (by positivity : 0 < L^3)]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (ne_top_of_lt hA)).mp hA
  exact (S i).scaled_regular_cut y ha (hS i) hL hE hui hli

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
