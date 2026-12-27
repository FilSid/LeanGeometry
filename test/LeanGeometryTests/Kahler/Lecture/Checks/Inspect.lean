module

import LeanGeometry.KahlerRicciFlow.NegativeClass
import LeanGeometry.Geometry.Kahler.ComponentPotential
import LeanGeometryTests.Kahler.Lecture.Reduction
import Mathlib.Util.AssertNoSorry

#check KAWA.exists_ddC_of_connected

example : KahlerLecture.ComponentReduction := @KAWA.exists_ddC_of_connected

open Lean Elab Command
-- Test the exported view. The standalone KahlerLecture client also audits
-- the private view and emits the complete tables.
#guard_msgs (drop info) in
run_cmd do
  let env ← getEnv
  let mut found := false
  for modName in env.header.moduleNames, mod in env.header.moduleData do
    if (`LeanGeometry).isPrefixOf modName then
      logInfo m!"MODULE {modName} {mod.constNames.size}"
      for name in mod.constNames do
        if name == ``KAWA.exists_ddC_of_connected then found := true
        let ax ← liftCoreM (Lean.collectAxioms name)
        for a in ax do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
            throwError "Forbidden axiom {a} at {name}"
        logInfo m!"AX {modName} {name} {ax}"
        let id := mkIdent name
        do
          elabCommand (← `(assert_no_sorry $id:ident))
        elabCommand (← `(#print axioms $id:ident))
  unless found do throwError "No public component reduction in the audited modules"
