module

public import LeanGeometry.Ilmanen1995.MaterialBoundaryOccurrenceHomeomorph
import LeanGeometry.Ilmanen1995.FiniteIntervalEndpointPairing

/-! # Pairing the two ports of each actual material corner -/

namespace LeanGeometry.Ilmanen1995

open Function Set

local notation "I" => unitInterval

variable {M : Type*} [TopologicalSpace M] {A : Set M} {S : Type}

/-- A port records which end of one fixed shore is visited. In particular,
the endpoint flag does not record the side of a slit. -/
@[expose] public def materialShoreEndpoint (lift : S → I → ↥(MaterialCutOpen.boundary A))
    (p : S × Bool) : ↥(MaterialCutOpen.boundary A) :=
  lift p.1 (if p.2 then 1 else 0)

/-- A two-entry table for each actual corner gives exactly one other port
at the same lifted point. The projection to the material space alone does
not enter this comparison. -/
public theorem existsUnique_other_materialShoreEndpoint
    (lift : S → I → ↥(MaterialCutOpen.boundary A))
    (hTable : ∀ p : S × Bool, Nonempty (Bool ≃
      {q : S × Bool // materialShoreEndpoint lift q = materialShoreEndpoint lift p}))
    (p : S × Bool) : ∃! q : S × Bool,
      q ≠ p ∧ materialShoreEndpoint lift q = materialShoreEndpoint lift p :=
  existsUnique_other_of_bool_fiber (materialShoreEndpoint lift) hTable p

/-- The actual corner table determines a unique fixed-point-free involution.
Its two-element orbits are exactly the fibers of endpoint evaluation. -/
public theorem exists_materialShoreEndpointPairing
    (lift : S → I → ↥(MaterialCutOpen.boundary A))
    (hTable : ∀ p : S × Bool, Nonempty (Bool ≃
      {q : S × Bool // materialShoreEndpoint lift q = materialShoreEndpoint lift p})) :
    ∃ pair : Equiv.Perm (S × Bool), Involutive pair ∧ (∀ p, pair p ≠ p) ∧
      ∀ p q, materialShoreEndpoint lift q = materialShoreEndpoint lift p ↔
        q = p ∨ q = pair p :=
  exists_endpoint_pairing_of_bool_fibers (materialShoreEndpoint lift) hTable

end LeanGeometry.Ilmanen1995
