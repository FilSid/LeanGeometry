module

import LeanGeometry.Geometry.Kahler.FiberProjection
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler Function Filter Topology
open scoped ContDiff

variable {n k r : ℕ}
local notation "V(" j ")" => (Fin j → ℂ)

example (σ : Fin n ≃ Fin k ⊕ Fin r) {F : V(n) → V(k)}
    {z : V(n)} (ha : ContDiffAt ℂ ω F z) (hs : Surjective (fderiv ℂ F z)) :
    ∃ (P : OpenPartialHomeomorph V(n) V(n)) (S : V(k) → V(n)),
      z ∈ P.target ∧ ContDiffAt ℂ ω P.symm z ∧ ContDiffAt ℂ ω P (P.symm z) ∧
      (∀ w ∈ P.source, F (P w) = horizontalProjection σ w) ∧
      S (F z) = z ∧ ContDiffAt ℂ ω S (F z) ∧
      (∀ᶠ v in 𝓝 (F z), S v ∈ P.target ∧ F (S v) = v) :=
  exists_projection_chart σ ha hs

assert_no_sorry LeanGeometry.Kahler.exists_projection_chart
