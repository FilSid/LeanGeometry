module

import LeanGeometry
import Lean.Elab.Command

/-! The default entry must remain usable without loading any PaperLib module. -/

open Lean in
run_cmd do
  for mod in (← getEnv).header.moduleNames do
    if (`PaperLib).isPrefixOf mod then
      throwError m!"Unexpected PaperLib import through LeanGeometry: {mod}"
