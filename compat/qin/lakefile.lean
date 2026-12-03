module

import Lake

open Lake DSL System

public section

package QinCompat where
  leanOptions := #[⟨`autoImplicit, false⟩]

def qinRevision := "13c41a632efb8fbf93101c8a20f2a9214ab33240"

require DifferentialGeometry from git "https://github.com/qinz1yang/differential-geometry.git" @ qinRevision

def qinSourceDir : FilePath := ".lake/build/qin-src"

/-- Build the two module-mode sources from the locked Git objects and the reviewed patch. -/
target prepareQin pkg : Unit := do
  let some upstream ← findPackageByName? `DifferentialGeometry
    | error "QinCompat requires DifferentialGeometry"
  let generator := pkg.dir / "prepare.py"
  let patch := pkg.dir / "qin-13c41a6-module.patch"
  let inputs := Job.mixArray #[← inputTextFile generator, ← inputTextFile patch]
  inputs.mapM fun _ =>
    proc { cmd := "python3", args := #[generator.toString, upstream.dir.toString, qinRevision,
      patch.toString, (pkg.dir / qinSourceDir).toString] }

@[default_target]
lean_lib QinCompat where
  srcDir := qinSourceDir
  roots := #[`QinCompat.Geometry.Metric.Basic, `QinCompat.Geometry.Connection.Trivial]
  needs := #[prepareQin]
