module

import LeanGeometry.KahlerRicciFlow.PotentialAndVolume
import LeanGeometry.KahlerRicciFlow.CalabiYau
import LeanGeometryTests.Kahler.Integration.VolumeCriterion
import Lean.Util.FoldConsts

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
  let mut names : NameSet := {}
  for modName in env.header.moduleNames, mod in env.header.moduleData do
    if modName == entry || subjects.contains modName then
      for name in mod.constNames do names := names.insert name
  for name in names do
    let some ci := env.find? name | throwError "Declaration is absent: {name}"
    for dep in ci.getUsedConstantsAsSet do
      if names.contains dep || (`KAWA).isPrefixOf dep then logInfo m!"EDGE {name} {dep}"
  let some criterion := env.find? ``KAWA.IsKahlerRicciFlowOn.bounded_topPower_iff_deRham_firstChern_zero
    | throwError "Missing public volume criterion"
  unless names.contains ``KAWA.topPowerIntegral &&
      criterion.getUsedConstantsAsSet.contains ``KAWA.topPowerIntegral do
    throwError "The public criterion no longer refers to the top exterior power"
