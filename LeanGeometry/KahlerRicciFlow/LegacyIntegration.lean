module

public import LeanGeometry.Bridges.Kahler.VolumeRatio
public import LeanGeometry.Geometry.Kahler.FirstMixedIntegral
public import LeanGeometry.Geometry.Kahler.Intersections
public import LeanGeometry.Geometry.Kahler.NefAndBig
public import LeanGeometry.Geometry.Kahler.NumericalDimension
public import LeanGeometry.Geometry.Kahler.TopPower
public import LeanGeometry.Geometry.Kahler.VolumeRigidity
public import LeanGeometry.Geometry.Riemannian.Divergence
public import LeanGeometry.KahlerRicciFlow.TimeSlab
import Batteries.Tactic.Alias

/-!
# Stable names for generated integration declarations

The original integration modules exported 32 generated proof helpers.
This opt-in import fixes their historical indices and gives each one a
direct alias in `KAWA.Legacy` for clients that require a literal name.
`test/independent/KahlerAuxiliary.lean` checks the compiled aliases.
-/

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting true
  let proofs : List (Name × List Nat) := [
    (`fieldInChart, [1]),
    (`kahlerMetricVolume, [1, 2, 3, 4]),
    (`mixedPowerIntegral, [1, 2, 3, 4]),
    (`mixedRatio, [1, 2, 3]),
    (`nefNumericalDimension, [1, 2, 3, 4]),
    (`positiveVolumeMeasure, [1, 2, 3, 4]),
    (`timeSlab, [1, 2, 3, 4]),
    (`topPowerIntegral, [1, 2, 3, 4]),
    (`topSelfIntersection, [1, 2, 3, 4])]
  for (stem, indices) in proofs do
    for i in indices do
      let source := (`KAWA ++ stem).str s!"_proof_{i}"
      let target := (`KAWA.Legacy ++ stem).str s!"proof_{i}"
      unless (env.find? source).isSome do throwError "Missing export {source}"
      elabCommand (← `(public alias $(mkIdent target):ident := $(mkIdent source):ident))
