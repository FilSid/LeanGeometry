module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! # Separating a finite orbit by a polydisc -/

public section
namespace LeanGeometry

open Filter Set Metric
open scoped Topology

variable {H : Type*} [Group H] [Fintype H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ))

local notation "E" => (Fin n → ℂ)

/-- Near the center every translated point avoids all coordinate circles.
Exactly the translates by the stabilizer of the center lie inside the polydisc. -/
theorem exists_polydisc_orbit_stabilizer (c : E) {U : Set E} (hu : U ∈ 𝓝 c) :
    ∃ R : Fin n → ℝ, (∀ i, 0 < R i) ∧
      univ.pi (fun i ↦ closedBall (c i) (R i)) ⊆ U ∧
      ∀ᶠ z in 𝓝 c, ∀ g : H, (∀ i, dist (ρ g z i) (c i) ≠ R i) ∧
        (ρ g z ∈ univ.pi (fun i ↦ ball (c i) (R i)) ↔ ρ g c = c) := by
  obtain ⟨ε, hε, hu'⟩ := Metric.mem_nhds_iff.mp hu
  have hs : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ (g : H) (i : Fin n),
      ρ g c i ≠ c i → r < dist (ρ g c i) (c i) := by
    refine eventually_all.mpr fun g ↦ eventually_all.mpr fun i ↦ ?_
    by_cases h : ρ g c i = c i
    · exact Eventually.of_forall fun _ hn ↦ (hn h).elim
    exact (eventually_lt_nhds (dist_pos.mpr h)).mono fun _ hr _ ↦ hr
  have hp : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hlt, hsep⟩ :=
    (hp.and (((eventually_lt_nhds hε).and hs).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨fun _ ↦ r, fun _ ↦ hr, ?_, eventually_all.mpr fun g ↦ ?_⟩
  · rw [← closedBall_pi c hr.le]
    exact (closedBall_subset_ball hlt).trans hu'
  have ha : ∀ᶠ z in 𝓝 c, ∀ i, dist (ρ g z i) (c i) ≠ r ∧
      (dist (ρ g z i) (c i) < r ↔ ρ g c i = c i) := by
    refine eventually_all.mpr fun i ↦ ?_
    have hd : ContinuousAt (fun z ↦ dist (ρ g z i) (c i)) c :=
      (((continuous_apply i).comp (ρ g).continuous).dist continuous_const).continuousAt
    by_cases h : ρ g c i = c i
    · have h₀ : dist (ρ g c i) (c i) < r := by simpa only [h, dist_self] using hr
      exact (hd.eventually (eventually_lt_nhds h₀)).mono fun _ hz ↦
        ⟨hz.ne, iff_of_true hz h⟩
    exact (hd.eventually (eventually_gt_nhds (hsep g i h))).mono fun _ hz ↦
      ⟨hz.ne', iff_of_false hz.not_gt h⟩
  filter_upwards [ha] with z hz
  refine ⟨fun i ↦ (hz i).1, fun h ↦ funext fun i ↦ (hz i).2.mp (h i (mem_univ i)), ?_⟩
  exact fun h i _ ↦ (hz i).2.mpr (congrFun h i)

end LeanGeometry
