module

import LeanGeometry.Analysis.MomentDualChart
import LeanGeometry.Analysis.MomentLevel
import Mathlib.Util.AssertNoSorry

open LeanGeometry Filter Set Topology
open scoped ContDiff

variable {L X : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] [TopologicalSpace X]

example {k d : ℕ} (H : Submodule ℝ L) (μ : X → L →L[ℝ] ℝ) (x : X)
    (e : OpenPartialHomeomorph X ((Fin k → ℂ) × (Fin d → ℂ)))
    (hx : x ∈ e.source) (he : e x = 0) (hμ : ContDiffAt ℝ ∞ (μ ∘ e.symm) 0)
    (α : Fin d → H →L[ℝ] ℝ)
    (hq : ∀ᶠ p in 𝓝 0, ∀ ξ : H, μ (e.symm p) ξ.val - μ x ξ.val = ∑ i, ‖p.2 i‖ ^ 2 * α i ξ)
    (hs : ∀ ξ : L, (∀ y : Fin k → ℂ, fderiv ℝ (μ ∘ e.symm) 0 (y,0) ξ = 0) → ξ ∈ H)
    (W : Set X) (hW : W ∈ 𝓝 x) :
    ∃ U ⊆ W, x ∈ U ∧ TauCeti.IsConvexChart μ U :=
  exists_isConvexChart_momentDual H μ x e hx he hμ α hq hs W hW

assert_no_sorry LeanGeometry.exists_isConvexChart_momentDual

-- Allow the isotropy directions and weights to vary at every point.
-- The level of a single moment component then stays connected on a proper cover.
example {Z : Type*} [TopologicalSpace Z] [T2Space Z] [ConnectedSpace Z]
    (μ : X → L →L[ℝ] ℝ) (hμ : IsProperMap μ)
    (hlocal : ∀ x : X, ∃ (H : Submodule ℝ L) (k d : ℕ)
      (e : OpenPartialHomeomorph X ((Fin k → ℂ) × (Fin d → ℂ))) (α : Fin d → H →L[ℝ] ℝ),
      x ∈ e.source ∧ e x = 0 ∧ ContDiffAt ℝ ∞ (μ ∘ e.symm) 0 ∧
      (∀ᶠ p in 𝓝 0, ∀ ξ : H, μ (e.symm p) ξ.val - μ x ξ.val = ∑ i, ‖p.2 i‖ ^ 2 * α i ξ) ∧
      ∀ ξ : L, (∀ y : Fin k → ℂ, fderiv ℝ (μ ∘ e.symm) 0 (y,0) ξ = 0) → ξ ∈ H)
    {p : Z → X} (hp : IsLocalHomeomorph p) (hpc : IsProperMap p)
    (ξ : L) (t : ℝ) : IsPreconnected {z | μ (p z) ξ = t} := by
  refine isPreconnected_level_comp_of_isConvexChart hμ ?_ hp hpc
    (ContinuousLinearMap.apply ℝ ℝ ξ).toLinearMap t
  intro x
  obtain ⟨H,k,d,e,α,hx,he,hg,hq,hs⟩ := hlocal x
  exact exists_isConvexChart_momentDual H μ x e hx he hg α hq hs
