module

import LeanGeometry.Geometry.Kahler.PrimitiveLower
import Mathlib.Util.AssertNoSorry

/-! # Section positivity from an ambient lower estimate -/

open LeanGeometry.Kahler
open KAWA Matrix Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology ComplexOrder

variable {n d m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {π : X → Y} {p : Y → Fin m → ℂ}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin d)
local notation "q" => euclideanModelEquiv d

example (w : ↥(closedForms n X)) (Φ : Flow ℝ X) (a : ℝ)
    (hm : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V(n),
      let H (t : ℝ) := Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((p ∘ π) ∘ e.val.symm) z)
    (hbound : ∀ (e : Chart n X) z, z ∈ e.val.target →
      π (e.val.symm z) ∈ regularValues n d π p → ∃ C > (0 : ℝ), ∀ v t, 0 ≤ t →
        ‖fderiv ℂ ((p ∘ π) ∘ e.val.symm) z v‖ ^ 2 ≤
          C * (star v ⬝ᵥ (rescaledMetricMatrix w Φ a e z t *ᵥ v)).re)
    (g : OpenPartialHomeomorph Y V(d)) (B : Opens E) (e : Chart n X) (R : V(d) → V(n))
    (hB : ∀ y ∈ B, let z := (euclideanModelEquiv d).symm y
      z ∈ g.target ∧ g.symm z ∈ regularValues n d π p ∧ IsEmbeddedChartAt p g (g.symm z) ∧
      R z ∈ e.val.target ∧ ContDiffAt ℂ ω R z ∧ π (e.val.symm (R z)) = g.symm z)
    {y : E} (hy : y ∈ B) :
    let z := (euclideanModelEquiv d).symm y
    let J := LinearMap.toMatrix' (fderiv ℂ R z).toLinearMap
    let L := limUnder atTop (rescaledMetricMatrix w Φ a e (R z))
    (Jᴴ * L * J).PosDef ∧ 0 < (Jᴴ * L * J).det.re :=
  section_limit_posDef w Φ a hm hh hbound g B e R hB hy

assert_no_sorry LeanGeometry.Kahler.section_limit_posDef
