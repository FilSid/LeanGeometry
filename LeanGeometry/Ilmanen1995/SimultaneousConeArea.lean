module

public import LeanGeometry.Ilmanen1995.FixedConeArea
import all LeanGeometry.Ilmanen1995.FixedConeArea
import Mathlib.Tactic.Linarith

/-! # Boundary cone control of all interior balls

A single full-measure set of admissible cutting radii suffices. Test a
countable dense collection of shifted balls, then enlarge the requested
ball slightly and approximate both parameters from that collection.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

namespace ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : ProperImmersedSurfaceSlice M E} {y : E} (K : S.RadialCoareaKernel y 1)
    [BorelSpace M] [T2Space M]

local notation "J" => Ioo (1:ℝ) 2
local notation "rad" => fun x : M ↦ ‖S.position x-y‖
local notation "shell" => (rad) ⁻¹' J
local notation "outer" => S.position ⁻¹' Metric.closedBall y 2

variable [SecondCountableTopology M] [IsManifold IP ∞ M] [MeasurableSpace E] [BorelSpace E]

open TopologicalSpace

/-- Every compact part split off a regular material cut satisfies the
cone estimate for almost every radius. There is no loss depending on
the ratio of the test radius to the distance from the boundary. -/
public theorem RadialCoareaKernel.ae_hasConeAreaBound :
    ∀ᵐ r ∂volume.restrict J, K.HasConeAreaBound r := by
  let := S.area_compact_finite
  let p := denseSeq (E × ℝ)
  let I := {n : ℕ // 0 < (p n).2}
  filter_upwards [ae_all_iff.mpr (fun n : I ↦ fixed_cone_ae K (p n.val).1 n.property)] with r hr
  intro A Z ha hz hd he ε δ hε hε' hδ hcurv hcone z hzy b hb
  by_contra! h
  let C := Real.pi + δ/2 + 6*ε
  let m := S.area.real (A ∩ S.position ⁻¹' Metric.ball z b)
  let W : Set (E × ℝ) := {v | v.1 ∈ Metric.ball y r ∧ b + dist z v.1 < v.2 ∧ C*v.2^2 < m}
  have ho : IsOpen W :=
    (Metric.isOpen_ball.preimage continuous_fst).inter
      ((isOpen_lt (continuous_const.add (continuous_const.dist continuous_fst)) continuous_snd).inter
        (isOpen_lt (continuous_const.mul (continuous_snd.pow 2)) continuous_const))
  have hc : Continuous (fun u : ℝ ↦ C*u^2) := continuous_const.mul (continuous_id.pow 2)
  have hsmall : ∀ᶠ u in 𝓝[>] b, C*u^2 < m :=
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h)
  obtain ⟨t,ht,ht'⟩ := (hsmall.and self_mem_nhdsWithin).exists
  have hw : W.Nonempty := ⟨(z,t),hzy,by simpa using (show b < t from ht'),ht⟩
  obtain ⟨n,hn⟩ := (denseRange_denseSeq (E × ℝ)).exists_mem_open ho hw
  change (p n).1 ∈ Metric.ball y r ∧ b + dist z (p n).1 < (p n).2 ∧ C*(p n).2^2 < m at hn
  have hpos : 0 < (p n).2 := lt_trans (add_pos_of_pos_of_nonneg hb dist_nonneg) hn.2.1
  have hl := hr ⟨n,hpos⟩ A Z ha hz hd he hε hε' hδ hcurv hn.1
    (hcone _ hn.1).1 (hcone _ hn.1).2
  have hsub : Metric.ball z b ⊆ Metric.ball (p n).1 (p n).2 := by
    intro w hw
    exact Metric.mem_ball.mpr ((dist_triangle w z (p n).1).trans_lt
      ((add_lt_add_left (Metric.mem_ball.mp hw) _).trans hn.2.1))
  exact hn.2.2.not_ge ((measureReal_mono (inter_subset_inter_right A (preimage_mono hsub))
    (ne_top_of_le_ne_top ha.measure_lt_top.ne (measure_mono inter_subset_left))).trans hl)

end ProperImmersedSurfaceSlice
end LeanGeometry.Ilmanen1995
