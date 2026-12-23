module
public import LeanGeometry.GMT.Rectifiable.TangentPlane
import Mathlib.Util.AssertNoSorry
open Lean in
run_cmd do
  let env := (← getEnv).setExporting true
  for n in [`LeanGeometry.GMT.HasFlatTangentAt, `LeanGeometry.GMT.HasUnitTangentAt, `LeanGeometry.GMT.HasFlatTangentAt.smul, `LeanGeometry.GMT.restrict_plane_eq_map, `LeanGeometry.GMT.restrict_plane_eq_map_volume, `LeanGeometry.GMT.hasUnitTangentAt_plane, `LeanGeometry.GMT.setIntegral_plane_pos, `LeanGeometry.GMT.HasFlatTangentAt.unique] do
    unless (env.find? n).isSome do throwError m!"Not exported: {n}"
    let some i := env.getModuleIdxFor? n | throwError m!"Missing provider: {n}"
    IO.println s!"Provider {n} {env.header.moduleNames[i.toNat]!}"
#print sig LeanGeometry.GMT.HasFlatTangentAt
assert_no_sorry LeanGeometry.GMT.HasFlatTangentAt
#print axioms LeanGeometry.GMT.HasFlatTangentAt
#print sig LeanGeometry.GMT.HasUnitTangentAt
assert_no_sorry LeanGeometry.GMT.HasUnitTangentAt
#print axioms LeanGeometry.GMT.HasUnitTangentAt
#print sig LeanGeometry.GMT.HasFlatTangentAt.smul
assert_no_sorry LeanGeometry.GMT.HasFlatTangentAt.smul
#print axioms LeanGeometry.GMT.HasFlatTangentAt.smul
#print sig LeanGeometry.GMT.restrict_plane_eq_map
assert_no_sorry LeanGeometry.GMT.restrict_plane_eq_map
#print axioms LeanGeometry.GMT.restrict_plane_eq_map
#print sig LeanGeometry.GMT.restrict_plane_eq_map_volume
assert_no_sorry LeanGeometry.GMT.restrict_plane_eq_map_volume
#print axioms LeanGeometry.GMT.restrict_plane_eq_map_volume
#print sig LeanGeometry.GMT.hasUnitTangentAt_plane
assert_no_sorry LeanGeometry.GMT.hasUnitTangentAt_plane
#print axioms LeanGeometry.GMT.hasUnitTangentAt_plane
#print sig LeanGeometry.GMT.setIntegral_plane_pos
assert_no_sorry LeanGeometry.GMT.setIntegral_plane_pos
#print axioms LeanGeometry.GMT.setIntegral_plane_pos
#print sig LeanGeometry.GMT.HasFlatTangentAt.unique
assert_no_sorry LeanGeometry.GMT.HasFlatTangentAt.unique
#print axioms LeanGeometry.GMT.HasFlatTangentAt.unique
