module

import LeanGeometry.GMT.QValued.DLSFlatTraceAll
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedFlatTrace
open LeanGeometry.QValued MeasureTheory Set Filter TauCeti TopologicalSpace
open scoped ENNReal Topology

example {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (w : W1p volume (normalHalfSpace (E := Source n) 0) p) :
    ∃ a : Source n → ℝ, MemLp a p volume ∧ (eLpNorm a p volume).toReal ≤ 4 * ‖w‖ ∧
      ∀ᵐ z ∂volume.restrict (normalHalfSpace (E := Source n) 0 : Set (WithLp 2 (ℝ × Source n))),
        z.ofLp.1 < 1 → |W1p.valueL w z - a z.ofLp.2| ≤
          ∫ t in Ioc 0 z.ofLp.1, ‖W1p.gradient w (WithLp.toLp 2 (t,z.ofLp.2))‖ :=
  dls_flat_trace_bound hp w

example {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (w : W1p volume (normalHalfSpace (E := Source n) 0) p) :
    ∃ a : Source n → ℝ, MemLp a p volume ∧ ∃ F : ℕ → Source n → ℝ,
      (∀ k, LocallyIntegrable (F k) volume) ∧
      (∀ᵐ y ∂volume, Tendsto (fun k => F k y) atTop (𝓝 0)) ∧
      ∀ k : ℕ, ∀ᵐ z ∂volume.restrict
        (normalHalfSpace (E := Source n) 0 : Set (WithLp 2 (ℝ × Source n))),
        z.ofLp.1 < 1/((k : ℝ)+1) → |W1p.valueL w z - a z.ofLp.2| ≤ F k z.ofLp.2 :=
  dls_flat_trace_all hp w


assert_no_sorry LeanGeometry.QValued.dls_slice_integrable
assert_no_sorry LeanGeometry.QValued.dls_flat_average_le
assert_no_sorry LeanGeometry.QValued.dls_flat_average_subseq
assert_no_sorry LeanGeometry.QValued.dls_flat_value_bound
assert_no_sorry LeanGeometry.QValued.dls_flat_test_error
assert_no_sorry LeanGeometry.QValued.dls_flat_test_vertical
assert_no_sorry LeanGeometry.QValued.dls_flat_trace_ambient
assert_no_sorry LeanGeometry.QValued.dls_flat_trace_bound
assert_no_sorry LeanGeometry.QValued.dls_flat_trace_all
assert_no_sorry LeanGeometry.QValued.dlsFlatAverage
assert_no_sorry LeanGeometry.QValued.dlsFlatTraceValue

end LeanGeometryTests.QValuedFlatTrace
