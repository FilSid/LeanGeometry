module

import LeanGeometry.LinearAlgebra.DiracExteriorPosDef
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Exterior
open scoped ComplexOrder

variable {n : ℕ} {A : M n}

example (hA : IsUnit A) : IsUnit (lift A) := lift_isUnit hA
example (hA : IsUnit A) : lift A⁻¹ = (lift A)⁻¹ := lift_inv hA
example (hA : A.PosSemidef) : (lift A).PosSemidef := lift_posSemidef hA
example (hA : A.PosDef) : (lift A).PosDef := lift_posDef hA

assert_no_sorry lift_isUnit
assert_no_sorry lift_inv
assert_no_sorry lift_posSemidef
assert_no_sorry lift_posDef
