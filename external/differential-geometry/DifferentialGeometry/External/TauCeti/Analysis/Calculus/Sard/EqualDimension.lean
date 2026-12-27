/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith, Codex
-/
/- Modified 2026-12 by the DifferentialGeometry project (Apache-2.0 §4(b) change notice): adapted to Lean 4.36.0 and Mathlib v4.36.0;
statements unchanged unless listed; see this package's MODIFICATIONS.md. -/
/- Modified by LeanGeometry on 2026-12-26. Delegate to Tau Ceti with a local Borel structure on the domain.
See the package MODIFICATIONS.md for the source and checks. -/
module

public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.Sard.EqualDimension

@[expose] public section

namespace MeasureTheory

open Function Measure Set

/-- **Sard's lemma in equal dimensions.** Let `E` and `F` be finite-dimensional real normed
spaces of equal dimension. If `f` is differentiable along `s` with derivative `f'`, and `f'` is
nowhere surjective on `s`, then `f '' s` has additive Haar measure zero in `F`.

Unlike the endomorphism version in Mathlib, the domain and codomain need not be the same normed
space and may carry unrelated norms and Haar measure normalizations. -/
theorem addHaar_image_eq_zero_of_not_surjective_fderivWithin
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {s : Set E} {f : E → F} {f' : E → E →L[ℝ] F}
    (ν : Measure F) [IsAddHaarMeasure ν]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hcrit : ∀ x ∈ s, ¬ Surjective (f' x)) : ν (f '' s) = 0 := by
  borelize E
  exact TauCeti.addHaar_image_eq_zero_of_not_surjective_fderivWithin ν hdim hf' hcrit

end MeasureTheory
