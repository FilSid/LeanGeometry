module
public import LeanGeometry.GMT.Density.Basic
import Mathlib.Util.AssertNoSorry
open Lean in
run_cmd do
  let env := (← getEnv).setExporting true
  for n in [`LeanGeometry.GMT.massRatio, `LeanGeometry.GMT.lowerDensity, `LeanGeometry.GMT.upperDensity, `LeanGeometry.GMT.HasDensityAt, `LeanGeometry.GMT.lowerDensity_le_upperDensity, `LeanGeometry.GMT.HasDensityAt.lowerDensity_eq, `LeanGeometry.GMT.HasDensityAt.upperDensity_eq, `LeanGeometry.GMT.massRatio_zero, `LeanGeometry.GMT.hasDensityAt_zero, `LeanGeometry.GMT.massRatio_volume, `LeanGeometry.GMT.hasDensityAt_volume] do
    unless (env.find? n).isSome do throwError m!"Not exported: {n}"
    let some i := env.getModuleIdxFor? n | throwError m!"Missing provider: {n}"
    IO.println s!"Provider {n} {env.header.moduleNames[i.toNat]!}"
#print sig LeanGeometry.GMT.massRatio
assert_no_sorry LeanGeometry.GMT.massRatio
#print axioms LeanGeometry.GMT.massRatio
#print sig LeanGeometry.GMT.lowerDensity
assert_no_sorry LeanGeometry.GMT.lowerDensity
#print axioms LeanGeometry.GMT.lowerDensity
#print sig LeanGeometry.GMT.upperDensity
assert_no_sorry LeanGeometry.GMT.upperDensity
#print axioms LeanGeometry.GMT.upperDensity
#print sig LeanGeometry.GMT.HasDensityAt
assert_no_sorry LeanGeometry.GMT.HasDensityAt
#print axioms LeanGeometry.GMT.HasDensityAt
#print sig LeanGeometry.GMT.lowerDensity_le_upperDensity
assert_no_sorry LeanGeometry.GMT.lowerDensity_le_upperDensity
#print axioms LeanGeometry.GMT.lowerDensity_le_upperDensity
#print sig LeanGeometry.GMT.HasDensityAt.lowerDensity_eq
assert_no_sorry LeanGeometry.GMT.HasDensityAt.lowerDensity_eq
#print axioms LeanGeometry.GMT.HasDensityAt.lowerDensity_eq
#print sig LeanGeometry.GMT.HasDensityAt.upperDensity_eq
assert_no_sorry LeanGeometry.GMT.HasDensityAt.upperDensity_eq
#print axioms LeanGeometry.GMT.HasDensityAt.upperDensity_eq
#print sig LeanGeometry.GMT.massRatio_zero
assert_no_sorry LeanGeometry.GMT.massRatio_zero
#print axioms LeanGeometry.GMT.massRatio_zero
#print sig LeanGeometry.GMT.hasDensityAt_zero
assert_no_sorry LeanGeometry.GMT.hasDensityAt_zero
#print axioms LeanGeometry.GMT.hasDensityAt_zero
#print sig LeanGeometry.GMT.massRatio_volume
assert_no_sorry LeanGeometry.GMT.massRatio_volume
#print axioms LeanGeometry.GMT.massRatio_volume
#print sig LeanGeometry.GMT.hasDensityAt_volume
assert_no_sorry LeanGeometry.GMT.hasDensityAt_volume
#print axioms LeanGeometry.GMT.hasDensityAt_volume
