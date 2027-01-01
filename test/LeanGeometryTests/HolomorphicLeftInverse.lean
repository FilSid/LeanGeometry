module

import LeanGeometry.Analysis.HolomorphicLeftInverse
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open Filter
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

example {I : Type*} [Fintype I] {F : E → I → ℂ} {x : E}
    (hF : ContDiffAt ℂ ω F x) (hi : Function.Injective (fderiv ℂ F x))
    {f : E → ℂ} (hf : ContDiffAt ℂ ω f x) :
    ∃ g : (I → ℂ) → ℂ, ContDiffAt ℂ ω g (F x) ∧ ∀ᶠ z in 𝓝 x, g (F z) = f z := by
  obtain ⟨G, hG, he⟩ := exists_contDiffAt_leftInverse_of_injective_fderiv hF hi
  have h : ContDiffAt ℂ ω f (G (F x)) := he.self_of_nhds.symm ▸ hf
  exact ⟨f ∘ G, h.comp _ hG, he.mono fun _ hz ↦ congrArg f hz⟩

assert_no_sorry exists_contDiffAt_leftInverse_of_injective_fderiv

end LeanGeometry
