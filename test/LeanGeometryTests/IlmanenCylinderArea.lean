module

import LeanGeometry.Ilmanen1995.CylinderSingular
import LeanGeometry.Ilmanen1995.CylinderArea
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenCylinderArea

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.ShrinkingCylinder

open MeasureTheory Set Function Filter Metric
open scoped Manifold ContDiff ENNReal Topology
local notation "P" => ℝ × ℝ
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "IP" => 𝓘(ℝ, P)
local notation "IE" => 𝓘(ℝ, E)
local notation "IR" => 𝓘(ℝ, ℝ)

theorem cylinder_flow_client :
    ContMDiffOn ((IR).prod IP) IE ∞ flow (Ico (0:ℝ) 1 ×ˢ univ) ∧
    (∀ t ∈ Ico (0:ℝ) 1, ∀ x, Injective (mfderiv IP IE (fun y ↦ flow (t,y)) x)) ∧
    (∀ t ∈ Ico (0:ℝ) 1, IsProperMap (fun x ↦ flow (t,x))) ∧
    (∀ t ∈ Ico (0:ℝ) 1, ∀ x, HasDerivAt (fun u ↦ flow (u,x))
      (materialImmersionMeanCurvature (fun w ↦ flow (t,w)) x) t) ∧
    (∀ z : E, ∀ r > 0,
      (∫⁻ w in ball z r, (Nat.card ↥((fun x ↦ flow (0,x)) ⁻¹' {w}) : ℝ≥0∞) ∂μHE[2]) ≤
        ENNReal.ofReal (8 * Real.pi * r^2)) ∧
    materialTwiceCappedGenus ∞ (univ : Set M) = 0 ∧
    ¬ ∃ G : ℝ × M → E, EqOn G flow (Ico (0:ℝ) 1 ×ˢ univ) ∧
      ContMDiffOn ((IR).prod IP) IE ∞ G (Icc (0:ℝ) 1 ×ˢ univ) :=
  by
    have eq (t : ℝ) : (fun x ↦ flow (t,x)) = slice (radius t) := rfl
    refine ⟨smooth, ?_, ?_, ?_, ?_, genus, no_extension⟩
    · intro t ht
      rw [eq t]
      exact immersion (radius_pos ht.2)
    · intro t ht
      rw [eq t]
      exact proper (radius_pos ht.2)
    · intro t ht
      rw [eq t]
      exact velocity ht.2
    · rw [eq 0]
      exact initial_bound (radius_pos zero_lt_one)

assert_no_sorry genus
assert_no_sorry smooth
assert_no_sorry closedEmbedding
assert_no_sorry immersion
assert_no_sorry arc_curvature
assert_no_sorry velocity
assert_no_sorry no_path
assert_no_sorry no_extension
assert_no_sorry initial_bound
assert_no_sorry cylinder_flow_client

end LeanGeometryTests.IlmanenCylinderArea
