module

import LeanGeometry.Geometry.Complex.LinearSliceOrbit
import Mathlib.Util.AssertNoSorry

open LeanGeometry Set MulAction

variable {G X : Type*} [CommGroup G] [MulAction G X] [TopologicalSpace X]
    {H : Subgroup G} [Finite H] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ρ : ContRepresentation ℂ H E)

example (x : X) :
    orbitStabilizer (Quotient.mk (orbitRel G X) x) = stabilizer G x :=
  orbitStabilizer_mk x

example (hi : Function.Injective ρ)
    {U : Set E} {p : E → orbitRel.Quotient G X}
    (hu : IsOpen U) (hc : ContinuousOn p U) (ho : IsOpenMap (U.domRestrict p))
    (hs : ∀ z ∈ U, orbitStabilizer (p z) =
      ((ContRepresentation.toRepresentation ℂ H E ρ).stabilizer z).map H.subtype)
    (D : Submodule ℂ E) (hne : (U ∩ (D : Set E)).Nonempty)
    (K : Subgroup G)
    (hd : Dense {q : ↥(p '' (U ∩ (D : Set E))) | orbitStabilizer q.val = K}) :
    IsOpen (p '' U ∩ {q | orbitStabilizer q ≤ K}) ∧
    p '' U ⊆ closure {q | orbitStabilizer q = ⊥} ∧
    (linearFixingSubgroup ρ D).map H.subtype = K := by
  obtain ⟨ho', hd'⟩ :=
    isOpen_dense_orbitStabilizer_eq_linearFixingSubgroup ρ hu hc ho hs D
  exact ⟨isOpen_image_inter_orbitStabilizer_le ρ ho hs K,
    image_subset_closure_free_orbits ρ hu hc hs hi,
    eq_of_isOpen_dense_orbitStabilizer (hne.image p) ho' hd' hd⟩

assert_no_sorry LeanGeometry.orbitStabilizer
assert_no_sorry LeanGeometry.orbitStabilizer_mk
assert_no_sorry LeanGeometry.isOpen_image_inter_orbitStabilizer_le
assert_no_sorry LeanGeometry.isOpen_dense_orbitStabilizer_eq_linearFixingSubgroup
assert_no_sorry LeanGeometry.image_subset_closure_free_orbits
assert_no_sorry LeanGeometry.eq_of_isOpen_dense_orbitStabilizer
