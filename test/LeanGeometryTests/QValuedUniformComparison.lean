module

import LeanGeometry.GMT.QValued.Regularity
import LeanGeometry.GMT.QValued.DLSUniformStep
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedUniformComparison
open LeanGeometry.QValued MeasureTheory Set Filter Topology Metric TopologicalSpace Bornology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

example (m Q : ℕ) [NeZero m] [NeZero Q] :
    ∃ α : ℝ≥0, 0 < α ∧ (m = 2 → (α:ℝ) = 1 / (Q:ℝ)) ∧
      ∀ (n : ℕ) [NeZero n] {U : Opens (Source m)} {f : Source m → Sym (Source n) Q},
        IsDirMinimizing U f → DLSInteriorHolder U f α :=
  dls_theorem_0_9 m Q

example (Q : ℕ) [NeZero Q] :
    ∃ C : ℝ, 0 < C ∧ C < 1 ∧ ∀ (n : ℕ) [NeZero n], DLSFillingBound 2 n Q C := by
  convert dls_strict_filling_uniform (d:=2) le_rfl Q using 3
  norm_num

example (m Q : ℕ) [NeZero m] [NeZero Q] (δ : ℝ) (hδ : δ < 1) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ (m = 2 → α = 1 / (Q:ℝ)) ∧
      ∀ (n : ℕ) [NeZero n] {c : Source m} {f : Source m → Sym (Source n) Q},
      IsDirMinimizing ⟨ball c 1,isOpen_ball⟩ f →
      ∀ x ∈ ball c δ, ∀ y ∈ ball c δ,
        matchingDist (dlsEssentialRep f x) (dlsEssentialRep f y) ≤
          C * Real.sqrt (dlsBallEnergy f c 1) * dist x y ^ α := by
  obtain ⟨α,hα,hα',hp,_,h⟩ := dls_theorem_3_9 m Q
  obtain ⟨C,_,hc⟩ := h δ hδ
  exact ⟨α,C,hα,hα',hp,fun n _ {_ _} hf => (hc n hf).2⟩

assert_no_sorry LeanGeometry.QValued.dls_near_collapsed
assert_no_sorry LeanGeometry.QValued.dls_diameter_finite
assert_no_sorry LeanGeometry.QValued.dls_center_estimate
assert_no_sorry LeanGeometry.QValued.dlsContract
assert_no_sorry LeanGeometry.QValued.dlsContract_one
assert_no_sorry LeanGeometry.QValued.dlsContract_zero
assert_no_sorry LeanGeometry.QValued.dlsContract_short
assert_no_sorry LeanGeometry.QValued.dlsContract_speed
assert_no_sorry LeanGeometry.QValued.dlsPinchScale
assert_no_sorry LeanGeometry.QValued.dlsPinchScale_mem
assert_no_sorry LeanGeometry.QValued.dlsPinchScale_parameter
assert_no_sorry LeanGeometry.QValued.dlsPinchScale_radial
assert_no_sorry LeanGeometry.QValued.dlsPinchScale_near
assert_no_sorry LeanGeometry.QValued.dlsPinchScale_far
assert_no_sorry LeanGeometry.QValued.dlsPinch
assert_no_sorry LeanGeometry.QValued.dlsPinch_left
assert_no_sorry LeanGeometry.QValued.dlsPinch_right
assert_no_sorry LeanGeometry.QValued.dlsPinch_lip
assert_no_sorry LeanGeometry.QValued.dlsPinch_speed
assert_no_sorry LeanGeometry.QValued.dlsPinchTime
assert_no_sorry LeanGeometry.QValued.dlsPinchShell
assert_no_sorry LeanGeometry.QValued.dlsPinchRate
assert_no_sorry LeanGeometry.QValued.dlsPinch_spatial
assert_no_sorry LeanGeometry.QValued.dlsPinchShell_trace
assert_no_sorry LeanGeometry.QValued.dlsPinchShell_bound
assert_no_sorry LeanGeometry.QValued.dls_shell_density_le
assert_no_sorry LeanGeometry.QValued.dlsPinchCost
assert_no_sorry LeanGeometry.QValued.dls_pinch_energy
assert_no_sorry LeanGeometry.QValued.dls_angular_step_uniform
assert_no_sorry LeanGeometry.QValued.dls_strict_filling_uniform
assert_no_sorry LeanGeometry.QValued.dls_proposition_3_10_uniform
assert_no_sorry LeanGeometry.QValued.dls_theorem_3_9_endpoint
assert_no_sorry LeanGeometry.QValued.dls_radial_exponent_uniform
assert_no_sorry LeanGeometry.QValued.dls_theorem_3_9
assert_no_sorry LeanGeometry.QValued.dls_theorem_0_9

end LeanGeometryTests.QValuedUniformComparison
