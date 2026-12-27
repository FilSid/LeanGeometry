module

import LeanGeometry.Bridges.Brakke.PaperLib
import LeanGeometry.MeanCurvatureFlow.Brakke.WholeSpace
import Mathlib.Util.AssertNoSorry

/-! Whole-space comparison, leaving the local formula unchanged. -/

open LeanGeometry MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ}

example {U : Set E} {V : Measure (E × OpenGA.Grassmannian E m)}
    (hm : 0 < m) (h : GMT.Varifold.IsIntegralOn U V) :
    IsIntegralVarifoldOn m U (Compat.toPaperLib V) :=
  Compat.toPaperLib_integral hm h

example {I : Set ℝ} {μ : ℝ → Measure E}
    (h : MeanCurvatureFlow.Brakke.IsIntegralBrakkeFlowOn m univ I μ) :
    MeasureTheory.IsIntegralBrakkeFlowOn m I μ :=
  Compat.toPaperLib_brakke h

assert_no_sorry LeanGeometry.Compat.isTestOn_univ
assert_no_sorry LeanGeometry.Compat.toPaperLib_varifold
assert_no_sorry LeanGeometry.Compat.toPaperLib_weight
assert_no_sorry LeanGeometry.Compat.toPaperLib_integral
assert_no_sorry LeanGeometry.Compat.toPaperLib_brakke
assert_no_sorry LeanGeometry.GMT.Varifold.RepresentsOn.weight_eq
