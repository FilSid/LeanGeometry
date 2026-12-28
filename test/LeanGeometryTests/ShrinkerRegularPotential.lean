module

import LeanGeometry.Bridges.Kahler.RegularPotential
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold Distributions

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)

example (hw : IsPositiveForm w)
    {f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯} (hs : hw.ricci + ddC n X f = w)
    (U : Opens X) (ψ : X → ℝ) {B : ℝ} (hb : ∀ x ∈ U, |ψ x| ≤ B)
    (hψ : IsWeakPotential w U ψ) :
    ∃ g : X → ℝ, ContinuousOn g U ∧ (∀ x ∈ U, |g x| ≤ B) ∧
      (∀ e : Chart n X, (ψ ∘ (euclideanChart e).symm) =ᵐ[
        (MeasureTheory.volume : Measure E).restrict (potentialDomain e U : Set E)] (g ∘ (euclideanChart e).symm)) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ U →
        ContDiffAt ℝ ∞ (g ∘ e.val.symm) z ∧ localDDC (g ∘ e.val.symm) z = w.val e z := by
  exact hw.exists_regular_potential hs U ψ hb hψ

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_regular_potential
