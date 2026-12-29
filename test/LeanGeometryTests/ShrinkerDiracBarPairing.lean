module

import LeanGeometry.Geometry.Kahler.DiracBarPairing
import Mathlib.Util.AssertNoSorry

noncomputable section
open LeanGeometry.Kahler LeanGeometry.Kahler.PolySection LeanGeometry.Exterior KAWA Matrix
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}

example (u v : PolySection hw f) : X → ℂ := u.barPair v

example (u v : PolySection hw f) (e : Chart n X) {z : Fin n → ℂ} (hz : z ∈ e.val.target) :
    u.barPair v (e.val.symm z) = ∑ i, star (wirtingerBar (u.coeff e) z (Pi.single i 1)) ⬝ᵥ
      (lift (metricMatrix w e z) *ᵥ raisedBar (metricMatrix w e) i (v.coeff e) z) :=
  u.barPair_chart v e hz

example (u v : PolySection hw f) : Continuous (u.barPair v) := u.barPair_continuous v

example (u v t : PolySection hw f) (x : X) :
    (u + v).barPair t x = u.barPair t x + v.barPair t x := barPair_add_left u v t x

assert_no_sorry barPair
assert_no_sorry barPair_chart
assert_no_sorry barPair_continuous
assert_no_sorry barPair_add_left
