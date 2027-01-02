meta import Lean

/- Appended after the defining import. Read the test as data. Never elaborate
its commands or infer a proof boundary from the spelling of ":=". -/
open Lean Elab Meta Parser

set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.proofs true
set_option pp.piBinderTypes true
set_option pp.funBinderTypes true

private meta def exampleSite (origin name client src : String) : Command.CommandElabM String := do
  let path := client.replace "." "/"
  let refs ← Server.Ilean.load s!".lake/build/lib/lean/{path}.ilean"
  unless refs.module.toString == client do throwError "wrong .ilean module for {client}"
  let some info := refs.references.get? (.const origin name)
    | throwError "no reference to {name} from {origin} in {client}"
  let input ← IO.FS.readFile src
  let ctx := mkInputContext input src
  let (_, start, _) ← parseHeader ctx
  let mut cursor := start
  repeat
    let (cmd, next, errs) := parseCommand ctx { env := ← getEnv, options := {} } cursor {}
    if isTerminalCommand cmd then break
    cursor := next
    if errs.hasErrors then continue
    if cmd.isOfKind ``Parser.Command.open then
      let d := cmd[1]
      -- Recover notation such as ∞ without executing local commands.
      if d.isOfKind ``Parser.Command.openScoped || d.isOfKind ``Parser.Command.openSimple then
        let names := if d.isOfKind ``Parser.Command.openScoped then d[1] else d[0]
        for ns in names.getArgs do modifyEnv fun env => parserExtension.activateScoped env ns.getId
    -- Install just the grammar of local notation such as "V(" j ")".
    -- Its expansion can depend on section variables and is never needed here.
    if let `(command| local notation $[$items:notationItem]* => $_) := cmd then
      let parts ← liftMacroM <| items.mapM Command.expandNotationItemIntoSyntaxItem
      discard <| Command.elabSyntax (← `(command| local syntax $[$parts:stx]* : term))
    unless cmd.isOfKind ``Parser.Command.declaration && cmd[1].isOfKind ``Parser.Command.example do
      continue
    let val := cmd[1][2]
    unless val.isOfKind ``Parser.Command.declValSimple do continue
    let rhs := val[1]
    let steps := match rhs with
      | `(by $ts:tactic*) => ts.getElems.map (·.raw)
      | _ => #[rhs]
    for step in steps do
      let some r := step.getRange? | continue
      for u in info.usages do
        if !u.parentDecl.endsWith "._example" then continue
        let a := ctx.fileMap.lspPosToUtf8Pos u.range.start
        let b := ctx.fileMap.lspPosToUtf8Pos u.range.end
        if r.start ≤ a && a < b && b ≤ r.stop then
          return s!"example RHS {src}:{u.startPosLine + 1}\n{r.start.extract input r.stop}"
  throwError "no parsed example RHS reference to {name} in {client}. Inspect with show --at without --full"

run_cmd
  let origin := (← IO.getEnv "LG_MODULE").getD ""
  let name := (← IO.getEnv "LG_NAME").getD ""
  let client := (← IO.getEnv "LG_CLIENT").getD ""
  let src := (← IO.getEnv "LG_CLIENT_FILE").getD ""
  let id := name.toName
  unless (← findModuleOf? id) == some origin.toName do throwError "wrong origin for {name}"
  let path := s!".lake/build/lib/lean/{origin.replace "." "/"}.olean"
  unless (← IO.FS.realPath (← findOLean origin.toName)) == (← IO.FS.realPath path) do
    throwError "wrong .olean path for {origin}"
  let site ← if client.isEmpty then pure "" else withoutModifyingEnv (exampleSite origin name client src)
  Command.liftTermElabM do
    logInfo (.ofFormatWithInfos (← PrettyPrinter.ppSignature id))
    let env ← getEnv
    if isStructure env id then
      let c ← getConstInfo id
      forallTelescope c.type fun params _ => do
        let type := mkAppN (mkConst id (c.levelParams.map Level.param)) params
        withLocalDeclD `self type fun self => do
          for field in getStructureFieldsFlattened env id (includeSubobjectFields := false) do
            logInfo m!"  {field} : {← inferType (← mkProjection self field)}"
  unless site.isEmpty do logInfo site
