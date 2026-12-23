import Lean.Environment
import Lean.Util.InstantiateLevelParams
open Lean

def readDecls (mods : Array Name) (lvl : OLeanLevel) : IO (Environment × NameMap (Name × ConstantInfo)) := do
  let env ← importModules (mods.map fun m => ({ module := m } : Import)) {} (level := lvl)
  let mut result : NameMap (Name × ConstantInfo) := {}
  for mod in mods do
    let some i := env.getModuleIdx? mod | throw (IO.userError s!"missing {mod}")
    let data := env.header.moduleData[i.toNat]!
    IO.println s!"module\t{mod}\t{data.constants.size}"
    for ci in data.constants do
      if isPrivateName ci.name then continue
      if result.contains ci.name then throw (IO.userError s!"duplicate {ci.name}")
      result := result.insert ci.name (mod, ci)
  return (env, result)

def kind (ci : ConstantInfo) : String :=
  match ci with
    | .defnInfo _ => "def"
    | .thmInfo _ => "theorem"
    | .axiomInfo _ => "axiom"
    | .opaqueInfo _ => "opaque"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
    | .inductInfo _ => "inductive"
    | .quotInfo _ => "quot"

private def binderNames : Expr → List (Name × BinderInfo)
  | .forallE n _ b bi => (n.eraseMacroScopes,bi) :: binderNames b
  | _ => []

def main (args : List String) : IO Unit := do
  let old :: level :: names := args | throw (IO.userError "old objects, level and two module lists required")
  initSearchPath (← findSysroot)
  let save ← searchPathRef.get
  let lvl := if level == "public" then OLeanLevel.exported else OLeanLevel.private
  let oldNames := (names.takeWhile (· != "-")).toArray.map String.toName
  let currentNames := ((names.dropWhile (· != "-")).drop 1).toArray.map String.toName
  searchPathRef.set (old :: save)
  let (ea, a) ← readDecls oldNames lvl
  searchPathRef.set save
  let (eb, b) ← readDecls currentNames lvl
  for (name, ma, ca) in a do
    let some (mb, cb) := b.find? name | IO.println s!"REMOVED\t{name}"; continue
    let compare (x v : Expr) :=
      let y := v.instantiateLevelParams cb.levelParams (ca.levelParams.map Level.param)
      if Expr.equal x y then "exact"
      else if x == y then "alpha"
      else if Kernel.isDefEqGuarded ea {} x y && Kernel.isDefEqGuarded eb {} x y then "defeq"
      else "CHECK"
    let status := if kind ca != kind cb || ca.levelParams.length != cb.levelParams.length then "HEADER"
      else compare ca.type cb.type
    let binder := if binderNames ca.type == binderNames cb.type then "same" else "BINDERS"
    let val := match ca, cb with
      | .defnInfo x, .defnInfo y => compare x.value y.value
      | _, _ => "-"
    IO.println s!"{status}\t{name}\t{kind ca}\t{ma}\t{mb}\t{val}\t{binder}\t{ca.levelParams}\t{cb.levelParams}"
  for (name, mb, _) in b do
    if !a.contains name then IO.println s!"ADDED\t{name}\t{mb}"
