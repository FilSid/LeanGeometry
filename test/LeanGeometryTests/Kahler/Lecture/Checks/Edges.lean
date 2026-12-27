module

import LeanGeometry.KahlerRicciFlow.NegativeClass
import LeanGeometry.Geometry.Kahler.ComponentPotential
import LeanGeometryTests.Kahler.Lecture.Reduction
import Lean.Util.FoldConsts

#check KAWA.exists_ddC_of_connected

example : KahlerLecture.ComponentReduction := @KAWA.exists_ddC_of_connected

open Lean Elab Command
-- Test the exported view. The standalone KahlerLecture client also audits
-- the private view and emits the complete tables.
#guard_msgs (drop info) in
run_cmd do
  let env ← getEnv
  let mut names : NameSet := {}
  for modName in env.header.moduleNames, mod in env.header.moduleData do
    if (`LeanGeometry).isPrefixOf modName then
      for name in mod.constNames do names := names.insert name
  for name in names do
    let some ci := env.find? name | throwError "Declaration is absent: {name}"
    for dep in ci.getUsedConstantsAsSet do
      if names.contains dep then logInfo m!"EDGE {name} {dep}"
  let some reduction := env.find? ``KAWA.exists_ddC_of_connected
    | throwError "Missing public reduction"
  unless names.contains ``KAWA.ddC && reduction.getUsedConstantsAsSet.contains ``KAWA.ddC do
    throwError "The public reduction no longer refers to ddC"
