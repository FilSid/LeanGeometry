module

import Lake

open Lake DSL System

public section

package QinCompat where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`maxSynthPendingDepth, 3⟩]

def qinRevision := "13c41a632efb8fbf93101c8a20f2a9214ab33240"

require DifferentialGeometry from git "https://github.com/qinz1yang/differential-geometry.git" @ qinRevision

def qinSourceDir : FilePath := ".lake/build/qin-src"

/-- Generate the metric, Euler and planar polygon modules from the pinned revision. -/
target prepareQin pkg : Unit := do
  let some upstream ← findPackageByName? `DifferentialGeometry
    | error "QinCompat requires DifferentialGeometry"
  let generator := pkg.dir / "prepare.py"
  let patch := pkg.dir / "qin-13c41a6-module.patch"
  let eulerPatch := pkg.dir / "qin-13c41a6-euler.patch"
  let polygonPatch := pkg.dir / "qin-13c41a6-polygon.patch"
  let inputs := Job.mixArray #[← inputTextFile generator, ← inputTextFile patch, ← inputTextFile eulerPatch,
    ← inputTextFile polygonPatch]
  inputs.mapM fun _ =>
    proc { cmd := "python3", args := #[generator.toString, upstream.dir.toString, qinRevision,
      patch.toString, eulerPatch.toString, polygonPatch.toString, (pkg.dir / qinSourceDir).toString] }

@[default_target]
lean_lib QinCompat where
  srcDir := qinSourceDir
  roots := #[`QinCompat.Geometry.Metric.Basic, `QinCompat.Geometry.Connection.Trivial,
    `QinCompat.Topology.SimplicialComplex.GeometricEulerCharacteristic,
    `QinCompat.External.ClassificationOfSurfaces.PrePolygonTriangulation]
  globs := #[.one `QinCompat.Geometry.Metric.Basic, .one `QinCompat.Geometry.Connection.Trivial,
    .one `QinCompat.Topology.SimplicialComplex.GeometricEulerCharacteristic, .submodules `QinCompat.Topology,
    .one `QinCompat.External.ClassificationOfSurfaces.PrePolygonTriangulation,
    .submodules `QinCompat.External]
  needs := #[prepareQin]
