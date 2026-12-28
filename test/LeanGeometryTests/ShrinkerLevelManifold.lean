module

import LeanGeometry.Geometry.Kahler.LevelManifold
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Filter Set Topology Function
open scoped ContDiff Manifold

variable {n k r : ℕ} {X : Type*} [TopologicalSpace X]
local notation "V(" j ")" => (Fin j → ℂ)
variable [ChartedSpace V(n) X] [IsManifold 𝓘(ℂ, V(n)) ω X] {A : Set X}

example (σ : Fin n ≃ Fin k ⊕ Fin r)
    (h : ∀ x : A, ∃ (e : Chart n X) (F : V(n) → V(k)),
      x.val ∈ e.val.source ∧ ContDiffAt ℂ ω F (e.val x.val) ∧
      Surjective (fderiv ℂ F (e.val x.val)) ∧
      ∀ᶠ w in 𝓝 x.val, w ∈ A ↔ F (e.val w) = F (e.val x.val)) :
    ∃ a : ChartedSpace V(r) A, letI := a
      IsManifold 𝓘(ℂ, V(r)) ω A ∧
      ∀ (d : Chart r A) (e : Chart n X) z, z ∈ d.val.target → (d.val.symm z).val ∈ e.val.source →
        let j := e.val ∘ Subtype.val ∘ d.val.symm
        ContDiffAt ℂ ω j z ∧ ∃ L : V(n) → V(r), ContDiffAt ℂ ω L (j z) ∧
          ∀ᶠ y in 𝓝 (d.val.symm z), L (e.val y.val) = d.val y := by
  exact exists_analytic_level_manifold σ h

assert_no_sorry LeanGeometry.Kahler.exists_analytic_level_manifold
