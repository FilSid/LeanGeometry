module

import LeanGeometry.Geometry.Kahler.DiracPairing
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler LeanGeometry.Kahler.PolySection LeanGeometry.Exterior Matrix
open scoped ContDiff Manifold Topology

noncomputable section
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)} {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
local notation "V" => (Fin n → ℂ)


example (u v : PolySection hw f) : X → ℂ := u.pair v

example (u v : PolySection hw f) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    u.pair v (e.val.symm z) = star (u.coeff e z) ⬝ᵥ lift (metricMatrix w e z) *ᵥ v.coeff e z :=
  pair_chart u v e hz

example (u v : PolySection hw f) : Continuous (u.pair v) :=
  pair_continuous u v

example (u : PolySection hw f) (x : X) : 0 ≤ (u.pair u x).re :=
  pair_nonneg u x

example (u : PolySection hw f) (h : ∀ x, (u.pair u x).re = 0) : u = 0 :=
  eq_zero_of_pair u h

example (u v : PolySection hw f) (x : X) : star (v.pair u x) = u.pair v x :=
  pair_conj u v x

example (u v t : PolySection hw f) (x : X) :
    (u + v).pair t x = u.pair t x + v.pair t x :=
  pair_add_left u v t x

example (c : ℂ) (u v : PolySection hw f) (x : X) :
    (c • u).pair v x = star c * u.pair v x :=
  pair_smul_left c u v x

assert_no_sorry PolySection.pair
assert_no_sorry PolySection.pair_chart
assert_no_sorry PolySection.pair_continuous
assert_no_sorry PolySection.pair_nonneg
assert_no_sorry PolySection.eq_zero_of_pair
assert_no_sorry PolySection.pair_conj
assert_no_sorry PolySection.pair_add_left
assert_no_sorry PolySection.pair_smul_left
