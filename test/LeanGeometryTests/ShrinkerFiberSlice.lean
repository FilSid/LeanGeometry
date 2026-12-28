module

import LeanGeometry.Geometry.Kahler.FiberSlice
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open Topology Function Set Filter
open scoped ContDiff

variable {n k r : ℕ}
local notation "V(" j ")" => (Fin j → ℂ)

example (σ : Fin n ≃ Fin k ⊕ Fin r) {F : V(n) → V(k)}
    {z : V(n)} (ha : ContDiffAt ℂ ω F z) (hs : Surjective (fderiv ℂ F z)) :
    ∃ (R : V(r) → V(n)) (L : V(n) → V(r)),
      R (L z) = z ∧
      (∀ᶠ w in 𝓝 z, ContDiffAt ℂ ω L w ∧ (F w = F z → R (L w) = w)) ∧
      ∀ᶠ v in 𝓝 (L z), ContDiffAt ℂ ω R v ∧ F (R v) = F z ∧ L (R v) = v := by
  exact exists_analytic_slice σ ha hs

assert_no_sorry LeanGeometry.Kahler.exists_analytic_slice

example {X : Type*} [TopologicalSpace X] {A : Set X}
    (σ : Fin n ≃ Fin k ⊕ Fin r) (e : OpenPartialHomeomorph X V(n)) (x : A)
    (hx : x.val ∈ e.source) {F : V(n) → V(k)} (ha : ContDiffAt ℂ ω F (e x.val))
    (hs : Surjective (fderiv ℂ F (e x.val)))
    (he : ∀ᶠ w in 𝓝 x.val, w ∈ A ↔ F (e w) = F (e x.val)) :
    ∃ (c : OpenPartialHomeomorph A V(r)) (L : V(n) → V(r)),
      x ∈ c.source ∧ ⇑c = L ∘ e ∘ Subtype.val ∧
      ∀ z ∈ c.target, (c.symm z).val ∈ e.source ∧
        ContDiffAt ℂ ω (e ∘ Subtype.val ∘ c.symm) z ∧
        ContDiffAt ℂ ω L (e (c.symm z).val) := by
  exact exists_analytic_level_chart σ e x hx ha hs he

assert_no_sorry LeanGeometry.Kahler.exists_analytic_level_chart
