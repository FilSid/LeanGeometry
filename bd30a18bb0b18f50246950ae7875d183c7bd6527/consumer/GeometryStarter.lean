module

import LeanGeometry.MeanCurvatureFlow.Gaussian

/-! # A positive weighted contribution to Gaussian area -/

open LeanGeometry.Huisken1990

example {E : Type*} [NormedAddCommGroup E] (n : ℕ) (x : E)
    {t t₀ weight : ℝ} (ht : t < t₀) (hw : 0 < weight) :
    0 < weight * backwardGaussian n t₀ x t :=
  mul_pos hw (backwardGaussian_pos n ht x)
