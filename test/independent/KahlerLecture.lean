import LeanGeometry.Geometry.Kahler.ComponentPotential
import LeanGeometry.Geometry.Kahler.Pluriharmonic
import LeanGeometry.KahlerRicciFlow.NegativeClass
import Lean.Util.FoldConsts
import Mathlib.Util.AssertNoSorry

#check KAWA.exists_ddC_of_connected

example :
    open KAWA in
    open scoped ContDiff Manifold in
    ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
      [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
      (w a : ↥(closedForms n X)), IsKahler w → IsExactForm a →
      (∀ (Y : Type) [TopologicalSpace Y] [ChartedSpace (Fin n → ℂ) Y]
        [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y],
        ∀ b c : ↥(closedForms n Y), IsKahler b → IsExactForm c →
          ∃ f : C^∞⟮𝓘(ℝ, Fin n → ℂ), Y; 𝓘(ℝ, ℝ), ℝ⟯, ddC n Y f = c) →
      ∃ f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯, ddC n X f = a ∧
        ∀ g : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯, ddC n X g = a →
          ∀ x : X, ∃ c : ℝ, ∀ y ∈ connectedComponent x, f y = g y + c := by
  intro n X _ _ _ _ _ w a hw ha h
  obtain ⟨f, hf⟩ := KAWA.exists_ddC_of_connected h hw ha
  refine ⟨f, hf, ?_⟩
  intro g hg x
  exact KAWA.potential_unique_on_component f g (hf.trans hg.symm) x

assert_no_sorry KAWA.exists_ddC_of_connected
assert_no_sorry KAWA.potential_unique_on_component

-- A regular client loads private declarations and proof bodies. Keep both
-- original audits here because the registered module clients see only exports.

-- Routine CI checks the applications above and runs the deployed whole-library
-- audit. Only the full path needs this additional migration table.
open Lean Elab Command
run_cmd do
  if (← IO.getEnv "PAPER_RETIREMENT") == some "false" then return
  let env ← getEnv
  for modName in env.header.moduleNames, mod in env.header.moduleData do
    if (`LeanGeometry).isPrefixOf modName then
      logInfo m!"MODULE {modName} {mod.constNames.size}"
      for name in mod.constNames do
        let ax ← liftCoreM (Lean.collectAxioms name)
        for a in ax do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
            throwError "Forbidden axiom {a} at {name}"
        logInfo m!"AX {modName} {name} {ax}"
        let id := mkIdent name
        do
          elabCommand (← `(assert_no_sorry $id:ident))
        elabCommand (← `(#print axioms $id:ident))

open Lean Elab Command
run_cmd do
  if (← IO.getEnv "PAPER_RETIREMENT") == some "false" then return
  let env ← getEnv
  let mut names : NameSet := {}
  for modName in env.header.moduleNames, mod in env.header.moduleData do
    if (`LeanGeometry).isPrefixOf modName then
      for name in mod.constNames do names := names.insert name
  for name in names do
    let some ci := env.find? name | throwError "Declaration is absent: {name}"
    for dep in ci.getUsedConstantsAsSet do
      if names.contains dep then logInfo m!"EDGE {name} {dep}"
