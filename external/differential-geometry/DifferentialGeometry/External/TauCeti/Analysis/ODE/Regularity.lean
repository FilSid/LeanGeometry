/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified by LeanGeometry on 2026-12-26. Specialize the official within-set regularity theorem to an open set.
See the package MODIFICATIONS.md for the source and checks. -/
module

public import TauCeti.Analysis.ODE.Regularity

public section

open Set
open scoped ContDiff

namespace TauCeti

/-- A solution of a first-order equation with a `C^n` right-hand side is `C^(n + 1)`. -/
theorem contDiffOn_succ_of_hasDerivAt_comp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ} {f : ℝ → F} {v : F → F} {s : Set ℝ} {u : Set F}
    (hs : IsOpen s) (hv : ContDiffOn ℝ n v u) (hfu : MapsTo f s u)
    (hf : ∀ t ∈ s, HasDerivAt f (v (f t)) t) :
    ContDiffOn ℝ (n + 1 : ℕ) f s := by
  simpa using TauCeti.contDiffOn_succ_of_hasDerivWithinAt_comp (n := n) hs.uniqueDiffOn
    hv hfu (fun x hx => (hf x hx).hasDerivWithinAt)

end TauCeti
