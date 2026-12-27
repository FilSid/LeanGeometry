/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified by LeanGeometry on 2026-12-26. Specialize the official uniform time window at the prescribed time.
See the package MODIFICATIONS.md for the source and checks. -/
module

public import TauCeti.Analysis.ODE.UniformTime

public section

open Filter Metric Set
open scoped NNReal Topology

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : E → E} {c : E}

/-- **Uniform time of existence.** For an autonomous vector field `g` that is `C^1` at `c` and a
neighbourhood `u` of `c`, there are a radius `r > 0` and a time `ε > 0` such that every initial
point in `ball c r` carries a solution of `f' t = g (f t)` on all of `Ioo (t₀ - ε) (t₀ + ε)`,
which moreover stays inside `u`.

Picard–Lindelöf alone gives a time of existence depending on the initial point; the content here
is that it can be chosen uniformly, and that the solutions do not escape a prescribed
neighbourhood. -/
theorem exists_forall_mem_ball_exists_eq_forall_mem_Ioo_hasDerivAt_and_mem [CompleteSpace E]
    (hg : ContDiffAt ℝ 1 g c) {u : Set E} (hu : u ∈ 𝓝 c) (t₀ : ℝ) :
    ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ x ∈ ball c r, ∃ f : ℝ → E, f t₀ = x ∧
      ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), HasDerivAt f (g (f t)) t ∧ f t ∈ u := by
  obtain ⟨r, hr, ε, hε, h⟩ := hg.exists_forall_mem_ball_exists_eq_forall_mem_Ioo_hasDerivAt_and_mem hu
  exact ⟨r, hr, ε, hε, h t₀⟩

end ODE
