module

import LeanGeometry.Geometry.Kahler.RegularFiber
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Filter Set Topology Function
open scoped ContDiff Manifold

variable {n k r d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
local notation "V(" j ")" => (Fin j → ℂ)
variable [ChartedSpace V(n) X] [IsManifold 𝓘(ℂ, V(n)) ω X]
    {π : X → Y} {p : Y → V(d)} {y : Y}

example (σ : Fin n ≃ Fin k ⊕ Fin r) (hπ : Continuous π)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → π (e.val.symm z) = y →
      ContDiffAt ℂ ω ((p ∘ π) ∘ e.val.symm) z) (hy : y ∈ regularValues n k π p) :
    ∃ a : ChartedSpace V(r) {x // π x = y}, letI := a
      IsManifold 𝓘(ℂ, V(r)) ω {x // π x = y} ∧
      ∀ (b : Chart r {x // π x = y}) (e : Chart n X) z, z ∈ b.val.target →
        (b.val.symm z).val ∈ e.val.source →
        let j := e.val ∘ Subtype.val ∘ b.val.symm
        ContDiffAt ℂ ω j z ∧ Injective (fderiv ℂ j z) ∧
          ∃ L : V(n) → V(r), ContDiffAt ℂ ω L (j z) ∧
            ∀ᶠ w in 𝓝 (b.val.symm z), L (e.val w.val) = b.val w := by
  exact exists_regular_fiber_manifold σ hπ hh hy

assert_no_sorry LeanGeometry.Kahler.exists_regular_fiber_manifold
