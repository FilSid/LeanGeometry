module

import LeanGeometry.Geometry.Kahler.DiracDegreeBounds
import Mathlib.Util.AssertNoSorry

open KAWA Matrix LeanGeometry.Kahler LeanGeometry.Kahler.PolySection LeanGeometry.Exterior
open scoped ContDiff Manifold ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)} {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}

local notation "W" => (Finset (Fin n) → ℂ)

example {G : M n} (hG : G.PosDef) (v : W) :
    (star v ⬝ᵥ lift G *ᵥ v).re ≤ ‖v ∅‖ ^ 2 +
      (star v ⬝ᵥ lift G *ᵥ (diagonal (fun I : Finset (Fin n) ↦ (I.card : ℂ)) *ᵥ v)).re :=
  norm_sq_le_scalar_add_degree hG v

example {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} {G : M n}
    (hA : A.PosSemidef) (hG : G.PosDef) (u : ι → W) :
    (star (fun i ↦ u i ∅) ⬝ᵥ (A *ᵥ fun i ↦ u i ∅)).re ≤
      (∑ i, star (u i) ⬝ᵥ (lift G *ᵥ (∑ j, A i j • u j))).re :=
  scalar_block_le hA hG u

example (g : ℕ → ℂ) :
    degreeMultiplier hw f g (vacuum hw f) = g 0 • vacuum hw f :=
  degreeMultiplier_vacuum hw f g

example (u : PolySection hw f) (x : X) : 0 ≤ (u.degreePair u x).re := degreePair_nonneg u x

example (u : PolySection hw f) (x : X) : 0 ≤ (u.barPair u x).re := barPair_nonneg u x

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

example (u : PolySection hw f) (x : X) :
    hw.barEnergy u.scalar x ≤ (u.barPair u x).re := barEnergy_scalar_le_barPair u x

example (g : ℕ → ℂ) (u : PolySection hw f) (x : X) :
    (degreeMultiplier hw f g u).scalar x = g 0 * u.scalar x := scalar_degreeMultiplier g u x

example (u : PolySection hw f) (c : ℂ) (x : X) :
    (u - c • vacuum hw f).degreePair (u - c • vacuum hw f) x = u.degreePair u x :=
  degreePair_sub_vacuum u c x

example (u : PolySection hw f) (x : X) :
    (u.pair u x).re ≤ ‖u.scalar x‖ ^ 2 + (u.degreePair u x).re :=
  pair_le_scalar_add_degreePair u x

example (u : PolySection hw f) (c : ℂ) (x : X) :
    ((u - c • vacuum hw f).pair (u - c • vacuum hw f) x).re ≤
      ‖u.scalar x - c‖ ^ 2 + (u.degreePair u x).re :=
  pair_sub_vacuum_le u c x

assert_no_sorry norm_sq_le_scalar_add_degree
assert_no_sorry scalar_block_le
assert_no_sorry degreeMultiplier_vacuum
assert_no_sorry degreePair_nonneg
assert_no_sorry barPair_nonneg
assert_no_sorry barEnergy_scalar_le_barPair
assert_no_sorry scalar_degreeMultiplier
assert_no_sorry degreePair_sub_vacuum
assert_no_sorry pair_le_scalar_add_degreePair
assert_no_sorry pair_sub_vacuum_le
