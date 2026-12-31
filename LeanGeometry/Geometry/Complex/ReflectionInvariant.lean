module

public import LeanGeometry.Geometry.Complex.ReflectionCoordinates

/-! # Normal coordinates under a finite abelian linear action

The full group preserves each reflecting hyperplane. It acts on the normal
coordinate by roots of unity even if the chosen complementary line is not invariant.
-/

public section
namespace LeanGeometry

open Set Complex

variable {H E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace ReflectionCoordinates

/-- The normal coordinate cuts out the original hyperplane. -/
theorem fst_eq_zero_iff [Group H] {ρ : ContRepresentation ℂ H E} {D : Submodule ℂ E}
    (B : ReflectionCoordinates ρ D) (z : E) : (B.e z).1 = 0 ↔ z ∈ D := by
  constructor
  · intro hz
    have he : z = ((B.e z).2 : E) := by
      apply B.e.injective
      rw [B.map_subtype]
      exact Prod.ext hz rfl
    exact he.symm ▸ (B.e z).2.property
  · exact fun hz ↦ congrArg Prod.fst (B.map_subtype ⟨z, hz⟩)

end ReflectionCoordinates

variable [CommGroup H] [Finite H] {ρ : ContRepresentation ℂ H E} {D : Submodule ℂ E}
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E ρ)

/-- For an abelian group each individual reflecting hyperplane is invariant. -/
theorem mapsTo_of_mem_reflectingHyperplanes (hD : D ∈ (σ).reflectingHyperplanes) (g : H) :
    MapsTo (ρ g) D D := by
  obtain ⟨a, -, rfl⟩ := (σ).mem_reflectingHyperplanes.mp hD
  intro z hz
  have ha : ρ a z = z := hz
  change ρ a (ρ g z) = ρ g z
  calc
    _ = ρ (a * g) z := by rw [map_mul]; rfl
    _ = ρ g (ρ a z) := by rw [mul_comm, map_mul]; rfl
    _ = _ := by rw [ha]

namespace ReflectionCoordinates

variable (B : ReflectionCoordinates ρ D)

/-- The normal coordinate transforms by the scalar computed at a unit normal lift. -/
theorem fst_action (hD : D ∈ (σ).reflectingHyperplanes) (g : H) (z : E) :
    (B.e (ρ g z)).1 = (B.e (ρ g (B.e.symm (1, 0)))).1 * (B.e z).1 := by
  let L := (LinearMap.fst ℂ ℂ D).comp B.e.toLinearEquiv.toLinearMap
  let v := B.e.symm (1, 0)
  have hv : L v = 1 := congrArg Prod.fst (B.e.apply_symm_apply (1, 0))
  have hd : z - L z • v ∈ D := by
    apply (B.fst_eq_zero_iff _).mp
    change L (z - L z • v) = 0
    rw [map_sub, map_smul, hv, smul_eq_mul, mul_one, sub_self]
  have he : L (ρ g (z - L z • v)) = 0 :=
    (B.fst_eq_zero_iff _).mpr (mapsTo_of_mem_reflectingHyperplanes hD g hd)
  rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul, sub_eq_zero, mul_comm] at he
  exact he

/-- Squared normal length is invariant under every group element, including
those that act nontrivially along the hyperplane. -/
theorem normSq_fst_action (hD : D ∈ (σ).reflectingHyperplanes) (g : H) (z : E) :
    normSq (B.e (ρ g z)).1 = normSq (B.e z).1 := by
  let v := B.e.symm (1, 0)
  let χ : H →* ℂ :=
    { toFun a := (B.e (ρ a v)).1
      map_one' := by
        rw [map_one]
        exact congrArg Prod.fst (B.e.apply_symm_apply (1, 0))
      map_mul' a b := by
        rw [map_mul]
        exact B.fst_action hD a (ρ b v) }
  have hχ : χ g ^ Nat.card H = 1 := by rw [← map_pow, pow_card_eq_one', map_one]
  rw [B.fst_action hD]
  change normSq (χ g * (B.e z).1) = _
  rw [map_mul, normSq_eq_norm_sq, norm_eq_one_of_pow_eq_one hχ Nat.card_pos.ne', one_pow, one_mul]

end ReflectionCoordinates
end LeanGeometry
