module

import LeanGeometry.Geometry.Kahler.ScalarDifferential
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)

example (hs : IsKahlerRicciShrinker w f a)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    let S := hs.positive.scalar ∘ e.val.symm
    ContDiffAt ℝ ∞ S z ∧ ∀ v : V,
      fderiv ℝ S z v = hs.positive.ricci.val e z ![hs.positive.chartGradient f e z, Complex.I • v] := by
  exact hs.scalar_differential e hz

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.scalar_differential
