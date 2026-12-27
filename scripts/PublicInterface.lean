module
import Lean

-- Read the same per-module transitive axiom arrays that Lean 4.36 uses
-- for imported declarations in #print axioms. Check every lookup below.
import all Lean.Util.CollectAxioms

open Lean

private def kind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo v => if v.hints.isAbbrev then "abbrev" else "def"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quotient"

private def node (tag : String) (args : Array Json) : Json := .arr (#[toJson tag] ++ args)

private partial def level : Level → Json
  | .zero => toJson 0
  | .succ u => node "succ" #[level u]
  | .max u v => node "max" #[level u, level v]
  | .imax u v => node "imax" #[level u, level v]
  | .param n => toJson n.toString
  | .mvar _ => panic! "unexpected level metavariable"

/- Like scripts/ilmanen_migration/Export.lean, encode the actual type expression
with de Bruijn indices. Preserve binder annotations and names. Ignore metadata.
Each module has its own DAG so a changed earlier module cannot shift its indices. -/
private structure Table where
  cache : ExprStructMap Nat := {}
  rows : Array Json := #[]

private partial def encode (e : Expr) : StateT Table IO Nat := do
  if let some id := (← get).cache[ExprStructEq.mk e]? then return id
  let arg (t : Expr) := toJson <$> encode t
  let row ← match e with
    | .bvar i => pure <| node "bvar" #[toJson i]
    | .sort u => pure <| node "sort" #[level u]
    | .const n us => pure <| node "const" #[toJson n.toString, toJson (us.map level)]
    | .app f a => pure <| node "app" #[← arg f, ← arg a]
    | .lam n t b i => pure <| node "lam" #[← arg t, ← arg b, toJson n.toString, toJson i.ctorIdx]
    | .forallE n t b i => pure <| node "forall" #[← arg t, ← arg b, toJson n.toString, toJson i.ctorIdx]
    | .letE n t v b nd => pure <| node "let" #[← arg t, ← arg v, ← arg b, toJson n.toString, toJson nd]
    | .lit (.natVal n) => pure <| node "nat" #[toJson n]
    | .lit (.strVal v) => pure <| node "str" #[toJson v]
    | .proj n i b => pure <| node "proj" #[← arg b, toJson n.toString, toJson i]
    | .mdata _ t => return ← encode t
    | .fvar _ | .mvar _ => throw <| IO.userError "Expected a closed declaration"
  let id := (← get).rows.size
  modify fun s => { cache := s.cache.insert e id, rows := s.rows.push row }
  return id

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let imports := args.toArray.map fun n => ({module := n.toName} : Import)
  -- An ordinary public import in module mode. Preserve public import edges
  -- per module so clients of one entry never inherit the others' exports.
  let env ← importModules imports {} (level := .exported) (leakEnv := true)
  let out ← IO.getStdout
  let mut total := 0
  let mut modules := 0
  for mod in env.header.modules, data in env.header.moduleData, i in [:env.header.modules.size] do
    if !mod.isExported then continue
    modules := modules + 1
    let axs := exportedAxiomsExt.getModuleEntries env i
    unless axs.size == data.constants.size && data.constants.size == data.constNames.size do
      throw (IO.userError s!"Incomplete data for {mod.module}")
    let mut decls := #[]
    let mut table := ({ } : Table)
    for ci in data.constants do
      if isPrivateName ci.name then continue
      unless (env.setExporting true).contains ci.name do
        throw (IO.userError s!"Unexpected hidden export {ci.name} from {mod.module}")
      let some (_, used) := axs.binSearch (ci.name, #[]) (fun a b => Name.quickLt a.1 b.1)
        | throw (IO.userError s!"Missing axioms for {ci.name} in {mod.module}")
      let (ty, next) ← (encode ci.type).run table
      table := next
      decls := decls.push <| .arr #[toJson ci.name.toString, toJson (kind ci),
        toJson (ci.levelParams.map Name.toString), toJson ty, toJson (used.map Name.toString)]
    total := total + decls.size
    let exported := data.imports.filter (·.isExported) |>.map (·.module.toString)
    let recd := Json.arr #[toJson mod.module.toString, toJson exported, .arr table.rows, .arr decls]
    out.putStrLn recd.compress
  out.putStrLn (Json.mkObj [("modules", toJson modules), ("declarations", toJson total)]).compress
  out.flush
