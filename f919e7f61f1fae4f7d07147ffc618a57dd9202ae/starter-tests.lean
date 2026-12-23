module
import GeometryStarter
import LeanGeometry.MeanCurvatureFlow.Gaussian
open LeanGeometry.Huisken1990
example {E : Type*} [NormedAddCommGroup E] (n : ℕ) (x : E)
    {t t₀ w : ℝ} (ht : t < t₀) (hw : 0 < w) :
    0 < w * backwardGaussian n t₀ x t :=
  mul_pos hw (backwardGaussian_pos n ht x)
example : 0 < (1 : ℝ) * backwardGaussian 0 1 (0 : ℝ) 0 :=
  mul_pos one_pos (backwardGaussian_pos 0 zero_lt_one _)
