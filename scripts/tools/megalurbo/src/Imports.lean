import Lean

open Lean

/-- Use the pinned parser and actual compiled import records, including meta imports. -/
def main (args : List String) : IO Unit := do
  let [file, lakePath] := args | throw (IO.userError "expected source and Lake search path")
  let lake := System.SearchPath.parse lakePath
  let cli ← searchPathRef.get
  let ctx := Parser.mkInputContext (← IO.FS.readFile file) file
  let (header, next, messages) ← Parser.parseHeader ctx
  if messages.hasErrors then throw (IO.userError "invalid import header")
  let imports := (Elab.HeaderSyntax.toModuleHeader header).imports
  IO.println (toJson next.pos.byteIdx).compress
  let mut pending := imports.map (·.module)
  let mut seen : NameSet := {}
  let mut roots : NameSet := {}
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let pkg := name.getRoot
    unless roots.contains pkg do
      roots := roots.insert pkg
      let some a ← SearchPath.findRootWithExt cli "olean" pkg
        | throw (IO.userError s!"missing Lean package {pkg}")
      let some b ← SearchPath.findRootWithExt lake "olean" pkg
        | throw (IO.userError s!"missing Lake package {pkg}")
      unless (← IO.FS.realPath a) == (← IO.FS.realPath b) do
        throw (IO.userError s!"inconsistent package {pkg} in Beam and Lean")
    let path ← findOLean name
    let (data, _) ← readModuleData path
    IO.println (toJson (pkg.toString (escape := false), path.toString)).compress
    pending := pending ++ data.imports.map (·.module)
