module
public import LeanGeometry.GMT.Rectifiable.HalfPlane
import Mathlib.Util.AssertNoSorry
open Lean in
run_cmd do
  let env := (← getEnv).setExporting true
  for n in [`LeanGeometry.GMT.HasFlatTangentAt.plane_subset, `LeanGeometry.GMT.halfPlane, `LeanGeometry.GMT.halfPlane_outsideCone_eq_empty, `LeanGeometry.GMT.hasDensityAt_halfPlane, `LeanGeometry.GMT.isClosed_halfPlane, `LeanGeometry.GMT.not_hasFlatTangentAt_halfPlane] do
    unless (env.find? n).isSome do throwError m!"Not exported: {n}"
    let some i := env.getModuleIdxFor? n | throwError m!"Missing provider: {n}"
    IO.println s!"Provider {n} {env.header.moduleNames[i.toNat]!}"
#print sig LeanGeometry.GMT.HasFlatTangentAt.plane_subset
assert_no_sorry LeanGeometry.GMT.HasFlatTangentAt.plane_subset
#print axioms LeanGeometry.GMT.HasFlatTangentAt.plane_subset
#print sig LeanGeometry.GMT.halfPlane
assert_no_sorry LeanGeometry.GMT.halfPlane
#print axioms LeanGeometry.GMT.halfPlane
#print sig LeanGeometry.GMT.halfPlane_outsideCone_eq_empty
assert_no_sorry LeanGeometry.GMT.halfPlane_outsideCone_eq_empty
#print axioms LeanGeometry.GMT.halfPlane_outsideCone_eq_empty
#print sig LeanGeometry.GMT.hasDensityAt_halfPlane
assert_no_sorry LeanGeometry.GMT.hasDensityAt_halfPlane
#print axioms LeanGeometry.GMT.hasDensityAt_halfPlane
#print sig LeanGeometry.GMT.isClosed_halfPlane
assert_no_sorry LeanGeometry.GMT.isClosed_halfPlane
#print axioms LeanGeometry.GMT.isClosed_halfPlane
#print sig LeanGeometry.GMT.not_hasFlatTangentAt_halfPlane
assert_no_sorry LeanGeometry.GMT.not_hasFlatTangentAt_halfPlane
#print axioms LeanGeometry.GMT.not_hasFlatTangentAt_halfPlane
