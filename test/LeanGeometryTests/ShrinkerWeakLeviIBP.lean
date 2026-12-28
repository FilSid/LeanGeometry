module

import LeanGeometry.Bridges.Kahler.WeakLeviIBP
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler MeasureTheory TopologicalSpace
open scoped Distributions

variable {n : ℕ} {U : Opens (EuclideanSpace ℂ (Fin n))}
local notation "E" => EuclideanSpace ℂ (Fin n)

example {f : E → ℝ} (hf : ContDiffOn ℝ 2 f U) (v : E) (η : 𝓓(U, ℝ)) :
    (∫ x, weakLevi η v x * f x) = ∫ x, η x * weakLevi f v x :=
  integral_weakLevi_eq hf v η

assert_no_sorry LeanGeometry.Kahler.integral_weakLevi_eq
