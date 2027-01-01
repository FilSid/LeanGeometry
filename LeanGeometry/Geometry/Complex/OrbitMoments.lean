module

public import LeanGeometry.Geometry.Complex.OrbitMomentInvariance
public import LeanGeometry.Geometry.Complex.OrbitMomentGrowth
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Topology.Maps.Proper.Basic
import LeanGeometry.Geometry.Complex.ShiftedCoordinateSums
import LeanGeometry.Geometry.Complex.ShiftedCoordinateProduct
import LeanGeometry.LinearAlgebra.FiniteSumSeparation
import LeanGeometry.Analysis.RadialProperMap
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # A proper holomorphic map separating the orbits of a finite linear action -/

public section
namespace LeanGeometry

open Set
open scoped ContDiff

variable {H : Type*} [Group H] [Fintype H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ))

/-- The coordinate sums of monomials of degree at most twice the
order of the group. The index `none` supplies a constant factor. -/
@[expose] noncomputable def orbitMoments (z : Fin n → ℂ) (a : H ⊕ H → Option (Fin n)) : ℂ :=
  ∑ g : H, ∏ i, (a i).elim 1 (ρ g z)

/-- Equality of the coordinate sums determines the orbit, including at
points with nontrivial stabilizer. -/
theorem orbitMoments_eq_iff (x y : Fin n → ℂ) :
    orbitMoments ρ x = orbitMoments ρ y ↔ ∃ g : H, ρ g x = y := by
  classical
  constructor
  · intro he
    let u := fun g ↦ ρ g y
    let v := fun g ↦ ρ g x
    have hy : y ∈ range u := ⟨1, by dsimp [u]; rw [map_one]; rfl⟩
    by_contra hx
    obtain ⟨a, b, hn, hz⟩ := exists_prod_shifted_coord_ne_zero y (Sum.elim u v)
    let P := fun z : Fin n → ℂ ↦ ∏ i, ((a i).elim 1 z - b i)
    apply sum_ne_sum_of_mem_range_of_notMem_range u v y P hy hx hn
      (fun i ↦ hz (.inl i)) (fun i ↦ hz (.inr i))
    exact sum_prod_sub_eq_of_sum_prod_option_eq (u := u) (v := v)
      (fun a ↦ congrFun he.symm a) a b
  · rintro ⟨g, rfl⟩
    exact ((contDiff_and_invariant_sum_prod_coordinates (I := H ⊕ H) ρ).2 g x).symm

theorem contDiff_orbitMoments [DecidableEq H] : ContDiff ℂ ω (orbitMoments ρ) :=
  (contDiff_and_invariant_sum_prod_coordinates (I := H ⊕ H) ρ).1

/-- The full moment map is proper even when the representation has a kernel. -/
theorem isProperMap_orbitMoments : IsProperMap (orbitMoments ρ) := by
  classical
  refine isProperMap_of_radial_growth (contDiff_orbitMoments ρ).continuous ?_
    (mul_norm_sub_le_norm_sub_orbitMoments (H ⊕ H) ρ)
  intro x hx
  obtain ⟨g, he⟩ := (orbitMoments_eq_iff ρ 0 x).mp hx.symm
  rw [← he, map_zero]

end LeanGeometry
