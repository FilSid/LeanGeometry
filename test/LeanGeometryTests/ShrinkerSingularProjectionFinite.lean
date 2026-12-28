module

import LeanGeometry.Geometry.Kahler.SingularProjectionFinite
import Mathlib.Util.AssertNoSorry

/-! # Noether normalization on the rational points of a quotient -/

open Ideal LeanGeometry.Kahler

example {k R : Type*} [Field k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    (I : Ideal R) [Nontrivial (R ⧸ I)] :
    ∃ s : ℕ, ∃ u : Fin s → R, ∀ y : Fin s → k,
      {χ : R →ₐ[k] k | I ≤ RingHom.ker χ.toRingHom ∧ ∀ i, χ (u i) = y i}.Finite := by
  obtain ⟨s, g, _, hg⟩ := exists_finite_inj_algHom_of_fg k (R ⧸ I)
  exact ⟨s, exists_finite_projection_of_quotient I g hg⟩

assert_no_sorry LeanGeometry.Kahler.exists_finite_projection_of_quotient
