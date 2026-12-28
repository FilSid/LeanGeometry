module

import LeanGeometry.Geometry.Kahler.PrimitiveLinearTest
import Mathlib.Util.AssertNoSorry

/-! # Recovering first derivatives from affine trace tests -/

open LeanGeometry.Kahler
open KAWA Matrix Complex
open scoped ContDiff

variable {d : ℕ}
local notation "V" => (Fin d → ℂ)

example (v : V) :
    ∃ f : V →L[ℝ] ℝ, ∀ φ : V → ℝ, ContDiff ℝ 2 φ → ∀ x,
      (leviMatrix (fderiv ℝ (fderiv ℝ (fun y ↦ f y * φ y)) x)).trace.re =
        f x * (leviMatrix (fderiv ℝ (fderiv ℝ φ) x)).trace.re +
          fderiv ℝ φ x v / 2 :=
  exists_levi_trace_product v

assert_no_sorry LeanGeometry.Kahler.exists_levi_trace_product
