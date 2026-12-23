module
import LeanGeometry.MeanCurvatureFlow.Gaussian

open LeanGeometry.Huisken1990

universe u
variable {G : Type u} [NormedAddCommGroup G]

theorem positiveWeightedKernel (n : ℕ) (z : G) (w t T : ℝ)
    (hw : 0 < w) (ht : t < T) : 0 < w * backwardGaussian n T z t := by
  apply mul_pos hw
  exact backwardGaussian_pos n ht z

theorem positiveTranslatedKernel (n : ℕ) (x y : G) (w t T : ℝ)
    (hw : 0 < w) (ht : t < T) :
    0 < w * ((4 * Real.pi * (T - t)) ^ (-((n : ℝ) / 2)) *
      Real.exp (-(‖x - y‖ ^ 2) / (4 * (T - t)))) :=
  positiveWeightedKernel n (x - y) w t T hw ht

example (z : G) (w t T : ℝ) (hw : 0 < w) (ht : t < T) :
    0 < w * backwardGaussian 0 T z t :=
  positiveWeightedKernel 0 z w t T hw ht

example : 0 < (1 : ℝ) * backwardGaussian 0 0 (1 : ℤ) (-1) :=
  positiveWeightedKernel 0 (1 : ℤ) 1 (-1) 0 one_pos neg_one_lt_zero

#print axioms positiveWeightedKernel
#print axioms positiveTranslatedKernel
#print axioms LeanGeometry.Huisken1990.backwardGaussian_pos
