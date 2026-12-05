module

import LeanGeometry.Huisken1990.Gaussian

open LeanGeometry.Huisken1990

-- This module deliberately has no other import.
example (n : ℕ) (T t x : ℝ) :
    backwardGaussian n T x t = (4 * Real.pi * (T - t)) ^ (-((n : ℝ) / 2)) *
      Real.exp (-‖x‖ ^ 2 / (4 * (T - t))) := rfl

example (n : ℕ) (T t x : ℝ) (ht : t < T) : 0 < backwardGaussian n T x t :=
  backwardGaussian_pos n ht x
