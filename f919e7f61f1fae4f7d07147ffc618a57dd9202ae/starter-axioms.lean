module

import Mathlib.Util.AssertNoSorry
import LeanGeometry.MeanCurvatureFlow.Gaussian

/-! # A positive weighted contribution to Gaussian area -/

open LeanGeometry.Huisken1990

theorem starterWeightProbe {E : Type*} [NormedAddCommGroup E] (n : ℕ) (x : E)
    {t t₀ weight : ℝ} (ht : t < t₀) (hw : 0 < weight) :
    0 < weight * backwardGaussian n t₀ x t :=
  mul_pos hw (backwardGaussian_pos n ht x)

assert_no_sorry starterWeightProbe
#print axioms starterWeightProbe
#print axioms LeanGeometry.Huisken1990.backwardGaussian_pos
