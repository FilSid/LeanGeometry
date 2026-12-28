module

import LeanGeometry.Geometry.Kahler.FiberDomains
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Function Filter Set Topology TopologicalSpace
open scoped ContDiff

variable {n k r : ℕ}
local notation "V(" j ")" => (Fin j → ℂ)
local notation "E(" j ")" => EuclideanSpace ℂ (Fin j)

example (σ : Fin n ≃ Fin k ⊕ Fin r) {F : V(n) → V(k)}
    {z : V(n)} (ha : ContDiffAt ℂ ω F z) (hs : Surjective (fderiv ℂ F z))
    {A : Set V(n)} {C : Set V(k)} (hA : A ∈ 𝓝 z) (hC : C ∈ 𝓝 (F z)) :
    ∃ (P : OpenPartialHomeomorph V(n) V(n)) (S : V(k) → V(n))
      (D : Opens E(n)) (B : Opens E(k)),
      z ∈ P.target ∧ S (F z) = z ∧ euclideanModelEquiv n (P.symm z) ∈ D ∧
      euclideanModelEquiv k (F z) ∈ B ∧
      (∀ y ∈ D, let v := (euclideanModelEquiv n).symm y
        v ∈ P.source ∧ P v ∈ A ∧ ContDiffAt ℂ ω P v ∧ ContDiffAt ℂ ω P.symm (P v) ∧
        F (P v) = horizontalProjection σ v ∧ euclideanModelEquiv k (horizontalProjection σ v) ∈ B) ∧
      ∀ x ∈ B, let u := (euclideanModelEquiv k).symm x
        u ∈ C ∧ S u ∈ A ∧ S u ∈ P.target ∧ ContDiffAt ℂ ω S u ∧ F (S u) = u ∧
        euclideanModelEquiv n (P.symm (S u)) ∈ D :=
  exists_projection_domains σ ha hs hA hC

assert_no_sorry LeanGeometry.Kahler.exists_projection_domains
