module

import LeanGeometry.KahlerRicciFlow.PotentialAndVolume
import LeanGeometry.KahlerRicciFlow.CalabiYau
import LeanGeometryTests.Kahler.Integration.VolumeCriterion
import Mathlib.Util.AssertNoSorry

#check KAWA.IsKahlerRicciFlowOn.bounded_topPower_iff_deRham_firstChern_zero

example : KahlerIntegration.UniformVolumeCriterion :=
  @KAWA.IsKahlerRicciFlowOn.bounded_topPower_iff_deRham_firstChern_zero

open Lean Elab Command
-- The registered test checks exports. The separate KahlerIntegration
-- client also checks private bodies and emits the complete tables.
#guard_msgs (drop info) in
run_cmd do
  let env ← getEnv
  -- The aggregate directly reexports the split subjects. Transitive imports
  -- also contain the earlier lectures, which have their own audit.
  let entry := `LeanGeometry.KahlerRicciFlow.PotentialAndVolume
  let some idx := env.getModuleIdx? entry | throwError "Missing integration entry"
  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing import data"
  let subjects := data.imports.filter (fun i ↦ i.isExported && (`LeanGeometry).isPrefixOf i.module)
    |>.map (·.module)
  unless subjects.contains `LeanGeometry.KahlerRicciFlow.CalabiYau do
    throwError "Missing Calabi–Yau criterion in the integration entry"
  let mut found := false
  for modName in env.header.moduleNames, mod in env.header.moduleData do
    if modName == entry || subjects.contains modName then
      logInfo m!"MODULE {modName} {mod.constNames.size}"
      for name in mod.constNames do
        if name == ``KAWA.IsKahlerRicciFlowOn.bounded_topPower_iff_deRham_firstChern_zero then found := true
        let ax ← liftCoreM (Lean.collectAxioms name)
        for a in ax do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
            throwError "Forbidden axiom {a} at {name}"
        logInfo m!"AX {modName} {name} {ax}"
        let id := mkIdent name
        do
          elabCommand (← `(assert_no_sorry $id:ident))
        elabCommand (← `(#print axioms $id:ident))
  unless found do throwError "No public volume criterion in the audited modules"
