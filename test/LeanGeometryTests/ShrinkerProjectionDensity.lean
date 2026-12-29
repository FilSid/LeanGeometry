module

import LeanGeometry.Bridges.Kahler.ShrinkerProjectionDensity
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Set Filter Function MeasureTheory
open scoped Manifold ContDiff
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))

variable {n m d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace V(n) X] [IsManifold I(n) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}
    {π : X → Y} {i : Y → V(m)}

example
    (hs : IsKahlerRicciShrinker w φ a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn φ (fun t ↦ Φ t x) univ)
    (hπ : IsProperMap π) (honto : Surjective π)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (hC : ∀ y ∈ regularValues n d π i, IsPreconnected (π ⁻¹' {y})) :
    HasConcaveProjectionDensities hs.positive
      (hs.positive.scalarTransport Φ (a * (n - d : ℕ))) π i d :=
  hs.hasConcaveProjectionDensities_of_regular_fibers hR Φ hγ hπ honto hh hC

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.hasConcaveProjectionDensities_of_regular_fibers
