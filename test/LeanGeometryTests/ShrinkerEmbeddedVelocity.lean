module

import LeanGeometry.Geometry.Kahler.EmbeddedVelocity
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open Filter KAWA
open scoped ContDiff Topology Manifold

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "W" => (Fin d → ℂ)

example {p : X → W} (e : Chart n X) {γ : ℝ → X} {t : ℝ}
    (hc : ContinuousAt γ t) (hx : γ t ∈ e.val.source)
    (hp : DifferentiableAt ℂ (p ∘ e.val.symm) (e.val (γ t)))
    (hl : ∃ l : W → V, DifferentiableAt ℂ l (p (γ t)) ∧ (l ∘ p) =ᶠ[𝓝 (γ t)] e.val)
    {v : V} (hv : HasDerivAt (p ∘ γ) (fderiv ℂ (p ∘ e.val.symm) (e.val (γ t)) v) t) :
    HasDerivAt (e.val ∘ γ) v t := by
  exact hasDerivAt_of_embedded e hc hx hp hl hv

assert_no_sorry LeanGeometry.Kahler.hasDerivAt_of_embedded
