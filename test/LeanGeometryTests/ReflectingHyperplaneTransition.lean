module

import LeanGeometry.Geometry.Complex.ReflectingHyperplaneTransition
import Mathlib.Util.AssertNoSorry

/-! The equivariance test allows different groups and representation spaces. -/

open LeanGeometry Filter
open scoped Manifold ContDiff Topology ENat

section
variable {H K E F : Type*} [Group H] [Group K]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (ρ : ContRepresentation ℂ H E) (τ : ContRepresentation ℂ K F)
    {z : E} {v : F}

local notation "R" => (ContRepresentation.toRepresentation ℂ H E ρ)
local notation "S" => (ContRepresentation.toRepresentation ℂ K F τ)

variable [Finite H] [Finite K]

example
    {m : WithTop ℕ∞} (hm : m ≠ 0) {A : E → F}
    (ha : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, F) m A z)
    (φ : (R).stabilizer z ≃* (S).stabilizer v)
    (he : ∀ᶠ a in 𝓝 z, ∀ g : (R).stabilizer z, A (ρ g.val a) = τ (φ g).val (A a)) :
    ∃ e : {P // P ∈ (R).reflectingHyperplanes ∧ z ∈ P} ≃
        {Q // Q ∈ (S).reflectingHyperplanes ∧ v ∈ Q},
      (∀ g : (R).stabilizer z,
        (ρ g.val).toLinearMap.fixedSubmodule.map (fderiv ℂ A z).toLinearMap =
          (τ (φ g).val).toLinearMap.fixedSubmodule) ∧
      (∀ P, P.val.map (fderiv ℂ A z).toLinearMap = (e P).val ∧
        ((linearFixingSubgroup ρ P.val).subgroupOf ((R).stabilizer z)).map φ.toMonoidHom =
          (linearFixingSubgroup τ (e P).val).subgroupOf ((S).stabilizer v) ∧
        Nat.card (linearFixingSubgroup ρ P.val) = Nat.card (linearFixingSubgroup τ (e P).val)) ∧
      ∀ᶠ a in 𝓝 z, ∀ P, a ∈ P.val ↔ A a ∈ (e P).val :=
  exists_reflectingHyperplanes_equiv ρ τ hm ha φ he

end

assert_no_sorry LeanGeometry.exists_reflectingHyperplanes_equiv
