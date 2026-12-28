module

import LeanGeometry.Geometry.Kahler.AnalyticDescent
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Filter Set Topology
open scoped ContDiff

variable {n d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] {π : X → Y}
local notation "W" => (Fin d → ℂ)

example {p : Y → W} (hd : ∀ U : Set Y, IsOpen U → ∀ h : Y → ℂ, ContinuousOn h U →
    (∀ (e : Chart n X) z, z ∈ e.val.target → π (e.val.symm z) ∈ U →
      DifferentiableAt ℂ ((h ∘ π) ∘ e.val.symm) z) →
    ∀ y ∈ U, ∃ H : W → ℂ, ContDiffAt ℂ ω H (p y) ∧ (H ∘ p) =ᶠ[𝓝 y] h) :
    HasAnalyticDescent n π p := hd

example {p : Y → W} (hd : HasAnalyticDescent n π p) (hp : IsEmbedding p)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → DifferentiableAt ℂ ((p ∘ π) ∘ e.val.symm) z)
    {Φ : Flow ℝ X} {Ψ : Flow ℝ Y}
    (hΦ : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source → DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    (he : ∀ t x, π (Φ t x) = Ψ t (π x)) (t : ℝ) (y : Y) :
    ∃ H : W → W, ContDiffAt ℂ ω H (p y) ∧ (H ∘ p) =ᶠ[𝓝 y] (p ∘ Ψ t) :=
  hd.hasHolomorphicGerm_of_flow hp.continuous hh hΦ he t y

assert_no_sorry LeanGeometry.Kahler.HasAnalyticDescent
assert_no_sorry LeanGeometry.Kahler.HasHolomorphicGerm
assert_no_sorry LeanGeometry.Kahler.HasAnalyticDescent.hasHolomorphicGerm_of_flow
