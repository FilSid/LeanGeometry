module

import LeanGeometry.Geometry.Kahler.DiracScalar
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler LeanGeometry.Kahler.PolySection
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)} {hw : IsPositiveForm w}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}

noncomputable example (u : PolySection hw f) :
    C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℂ), ℂ⟯ := scalar u

example (u : PolySection hw f) (e : Chart n X) {z : Fin n → ℂ} (hz : z ∈ e.val.target) :
    u.scalar (e.val.symm z) = u.coeff e z ∅ := scalar_apply u e hz

example (u : PolySection hw f) (x : X) :
    (vacuum hw f).pair u x = u.scalar x := pair_vacuum_left u x

example (u : PolySection hw f) (x : X) :
    u.pair (vacuum hw f) x = star (u.scalar x) := pair_vacuum_right u x

example (x : X) : (vacuum hw f).scalar x = 1 := scalar_vacuum hw f x

example {u : PolySection hw f} (hu : u ∈ grade hw f 1) (x : X) :
    u.scalar x = 0 := scalar_eq_zero_of_mem_grade_one hu x

assert_no_sorry scalar
assert_no_sorry scalar_apply
assert_no_sorry pair_vacuum_left
assert_no_sorry pair_vacuum_right
assert_no_sorry scalar_vacuum
assert_no_sorry scalar_eq_zero_of_mem_grade_one
