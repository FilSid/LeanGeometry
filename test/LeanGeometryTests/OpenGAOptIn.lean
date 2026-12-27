module

import LeanGeometry

/-! Ordinary clients can use mass without enabling the joint topology. -/

example (V : OpenGA.Varifold ℝ 1) : V.mass = V.weightMeasure Set.univ := by
  fail_if_success
    have : TopologicalSpace (OpenGA.Varifold ℝ 1) := inferInstance
  exact V.mass_eq_weightMeasure_univ
