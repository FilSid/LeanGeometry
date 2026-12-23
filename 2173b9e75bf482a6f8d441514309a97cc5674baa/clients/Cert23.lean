module
public import LeanGeometry.GMT.Varifold.Basic
import Mathlib.Util.AssertNoSorry
-- Expected provider LeanGeometry.GMT.Varifold.weight LeanGeometry.GMT.Varifold.Basic
-- Expected provider LeanGeometry.GMT.Varifold.IsOn LeanGeometry.GMT.Varifold.Basic
-- Expected provider LeanGeometry.GMT.Varifold.weight_apply LeanGeometry.GMT.Varifold.Basic
-- Expected provider MeasureTheory.Measure.restrict_map Mathlib.MeasureTheory.Measure.Restrict
open Lean in
run_cmd do
  let env := (← getEnv).setExporting true
  for n in [`LeanGeometry.GMT.Varifold.weight, `LeanGeometry.GMT.Varifold.IsOn, `LeanGeometry.GMT.Varifold.weight_apply, `MeasureTheory.Measure.restrict_map] do
    unless (env.find? n).isSome do throwError m!"Not exported: {n}"
    let some i := env.getModuleIdxFor? n | throwError m!"Missing provider: {n}"
    IO.println s!"Provider {n} {env.header.moduleNames[i.toNat]!}"
#print sig LeanGeometry.GMT.Varifold.weight
assert_no_sorry LeanGeometry.GMT.Varifold.weight
#print axioms LeanGeometry.GMT.Varifold.weight
#print sig LeanGeometry.GMT.Varifold.IsOn
assert_no_sorry LeanGeometry.GMT.Varifold.IsOn
#print axioms LeanGeometry.GMT.Varifold.IsOn
#print sig LeanGeometry.GMT.Varifold.weight_apply
assert_no_sorry LeanGeometry.GMT.Varifold.weight_apply
#print axioms LeanGeometry.GMT.Varifold.weight_apply
#print sig MeasureTheory.Measure.restrict_map
assert_no_sorry MeasureTheory.Measure.restrict_map
#print axioms MeasureTheory.Measure.restrict_map
