module

import Lake

open Lake DSL System

public section

package OpenGACompat where
  leanOptions := #[⟨`autoImplicit, false⟩]

def openGARevision := "91145620382c5e7d138ebaa77f921b316161b95d"

require OpenGALib from git "https://github.com/CloK-Lab/OpenGA.git" @ openGARevision

def openGASourceDir : FilePath := ".lake/build/openga-src"

/-- Prepare the finite-area parametrized varifold and its OpenGA imports. -/
target prepareOpenGA pkg : Unit := do
  let some upstream ← findPackageByName? `OpenGALib
    | error "OpenGACompat requires OpenGALib"
  let generator := pkg.dir / "prepare.py"
  let patch := pkg.dir / "openga-9114562-module.patch"
  let inputs := Job.mixArray #[← inputTextFile generator, ← inputTextFile patch]
  inputs.mapM fun _ =>
    proc { cmd := "python3", args := #[generator.toString, upstream.dir.toString, openGARevision,
      patch.toString, (pkg.dir / openGASourceDir).toString] }

@[default_target]
lean_lib OpenGACompat where
  srcDir := openGASourceDir
  roots := #[
    `OpenGACompat.Algebraic.Auxiliary.OrthonormalBasisDiagonal,
    `OpenGACompat.Analysis.AreaEnergy,
    `OpenGACompat.GeometricMeasureTheory.Grassmannian,
    `OpenGACompat.GeometricMeasureTheory.Varifold,
    `OpenGACompat.GeometricMeasureTheory.Varifold.Parametrization]
  needs := #[prepareOpenGA]
