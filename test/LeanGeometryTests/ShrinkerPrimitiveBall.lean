module

import LeanGeometry.Geometry.Kahler.PrimitiveBall
import Mathlib.Util.AssertNoSorry

/-! # Proper submersion over a regular base ball -/

open LeanGeometry.Kahler
open KAWA MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology

variable {n d r m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X]
    {π : X → Y} {p : Y → Fin m → ℂ}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin d)
local notation "q" => euclideanModelEquiv d

example (hπ : IsProperMap π)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((p ∘ π) ∘ e.val.symm) z)
    (g : OpenPartialHomeomorph Y V(d)) (B : Opens E)
    (hB : ∀ y ∈ B, let v := (euclideanModelEquiv d).symm y
      v ∈ g.target ∧ g.symm v ∈ regularValues n d π p ∧ IsEmbeddedChartAt p g (g.symm v)) :
    ∃ U : Opens X, (∀ x, x ∈ U ↔ π x ∈ g.source ∧ q (g (π x)) ∈ B) ∧
      let u := fun x : U ↦ g (π x.val)
      (∀ x : U, q (u x) ∈ B) ∧
      (∀ K : Set E, IsCompact K → K ⊆ B → IsCompact ((q ∘ u) ⁻¹' K)) ∧
      ∀ (e : Chart n U) z, z ∈ e.val.target →
        ContDiffAt ℂ ω (u ∘ e.val.symm) z ∧
        Function.Surjective (fderiv ℂ (u ∘ e.val.symm) z) :=
  regular_open_preimage hπ hh g B hB

assert_no_sorry LeanGeometry.Kahler.regular_open_preimage

example [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    (σ : Fin n ≃ Fin d ⊕ Fin r)
    (hπ : IsProperMap π) (hp : Continuous p)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((p ∘ π) ∘ e.val.symm) z)
    (e : Chart n X) {x : X} (hx : x ∈ e.val.source)
    {g : OpenPartialHomeomorph Y V(d)} (hg : IsEmbeddedChartAt p g (π x))
    (hr : π x ∈ regularValues n d π p) :
    ∃ (B : Opens E) (U : Opens X) (R : V(d) → V(n)),
      x ∈ U ∧ R (g (π x)) = e.val x ∧ IsConnected (B : Set E) ∧ volume (B : Set E) < ⊤ ∧
      (∃ ρ > 0, (B : Set E) = ball (q (g (π x))) ρ) ∧
      (∀ a, a ∈ U ↔ π a ∈ g.source ∧ q (g (π a)) ∈ B) ∧
      (∀ y ∈ B, let v := (euclideanModelEquiv d).symm y
        v ∈ g.target ∧ g.symm v ∈ regularValues n d π p ∧ IsEmbeddedChartAt p g (g.symm v) ∧
        R v ∈ e.val.target ∧ ContDiffAt ℂ ω R v ∧ π (e.val.symm (R v)) = g.symm v) ∧
      let u := fun a : U ↦ g (π a.val)
      (∀ a : U, q (u a) ∈ B) ∧
      (∀ K : Set E, IsCompact K → K ⊆ B → IsCompact ((q ∘ u) ⁻¹' K)) ∧
      ∀ (f : Chart n U) z, z ∈ f.val.target →
        ContDiffAt ℂ ω (u ∘ f.val.symm) z ∧ Function.Surjective (fderiv ℂ (u ∘ f.val.symm) z) :=
  exists_regular_inverse_ball σ hπ hp hh e hx hg hr

assert_no_sorry LeanGeometry.Kahler.exists_regular_inverse_ball
