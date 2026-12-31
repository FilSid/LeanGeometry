import Lean

/- Append this file after the client's imports and before `#premise <conclusion>`.
Only test unification of conclusions. The caller still has to supply hypotheses. -/

open Lean Elab Meta in
elab "#premise " term:term : command => Command.liftTermElabM do
  let names := ((← IO.getEnv "LG_CANDIDATES").getD "").splitOn "\n"
    |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
  if names.isEmpty then throwError "set LG_CANDIDATES to newline-separated declaration names"
  let pattern ← Term.withoutErrToSorry <| Term.elabType term
  Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
  -- Reopen holes as assignable metavariables, preserving repeated named holes.
  let template ← abstractMVars pattern
  let env ← getEnv
  for name in names do
    let some decl := env.find? name.toName | continue
    -- Roll back assignments to goal holes and universes after each candidate.
    let hit ← withoutModifyingState <| withReducible do
      let ty := decl.instantiateTypeLevelParams (← mkFreshLevelMVars decl.numLevelParams)
      -- Keep theorem variables rigid. Otherwise a specialization of
      -- associativity can masquerade as commutativity.
      forallTelescopeReducing ty fun _ result => do
        let (_, _, goal) ← openAbstractMVarsResult template
        isDefEq result goal
    if hit then IO.println name
