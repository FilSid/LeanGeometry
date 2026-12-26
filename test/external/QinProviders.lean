module

import DifferentialGeometry.Topology.Simplex.Coordinates
import TauCeti.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex
import TauCeti.Geometry.Convex.ConvexSpace.LocallyPathConnectedSpaceStdSimplex
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import LeanGeometry.Imports.Bundles
import Mathlib.Util.AssertNoSorry

open Convexity CovariantDerivative
open scoped Manifold ContDiff

example : ContractibleSpace (StdSimplex ℝ ℕ) := inferInstance
example : ContractibleSpace (StdSimplex ℝ (Fin 3)) := inferInstance
example : LocallyPathConnectedSpace (StdSimplex ℝ Empty) := inferInstance
example (I : Type*) [Finite I] [Nonempty I] : ContractibleSpace (StdSimplex ℝ I) :=
  StdSimplex.qinContractibleSpaceOfFinite
example (I : Type*) [Finite I] : LocallyPathConnectedSpace (StdSimplex ℝ I) :=
  StdSimplex.qinLocallyPathConnectedSpaceOfFinite

example (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F] :
    ContMDiffCovariantDerivative
      (CovariantDerivative.trivial (I := 𝓘(𝕜)) (M := 𝕜) F) ∞ := inferInstance

example {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M] :
    ContMDiffCovariantDerivative (CovariantDerivative.trivial (I := I) (M := M) ℝ) ∞ :=
  inferInstance

example (f : ℝ → ℝ) (x : ℝ) :
    CovariantDerivative.trivial (I := 𝓘(ℝ)) (M := ℝ) ℝ f x = mvfderiv 𝓘(ℝ) f x :=
  CovariantDerivative.trivial_apply ℝ f x

assert_no_sorry Convexity.StdSimplex.qinContractibleSpaceOfFinite
assert_no_sorry Convexity.StdSimplex.qinLocallyPathConnectedSpaceOfFinite
assert_no_sorry CovariantDerivative.trivial_contMDiff

open Lean in
run_cmd do
  let env ← getEnv
  let upstream := `TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
  for (name, expected) in [
      (`CovariantDerivative.trivial, upstream),
      (`CovariantDerivative.trivial_apply, upstream),
      (`CovariantDerivative.trivial_contMDiff, `LeanGeometry.Imports.Bundles),
      (`Convexity.StdSimplex.contractibleSpace,
        `TauCeti.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex),
      (`Convexity.StdSimplex.locallyPathConnectedSpace,
        `TauCeti.Geometry.Convex.ConvexSpace.LocallyPathConnectedSpaceStdSimplex),
      (`Convexity.StdSimplex.qinContractibleSpaceOfFinite, `DifferentialGeometry.Topology.Simplex.Coordinates),
      (`Convexity.StdSimplex.qinLocallyPathConnectedSpaceOfFinite, `DifferentialGeometry.Topology.Simplex.Coordinates)] do
    let some index := env.getModuleIdxFor? name
      | throwError m!"Missing declaration {name}"
    let provider := env.header.moduleNames[index.toNat]!
    unless provider == expected do
      throwError m!"Unexpected provider of {name}, got {provider} and expected {expected}"

#synth ContractibleSpace (StdSimplex ℝ (Fin 3))
#synth LocallyPathConnectedSpace (StdSimplex ℝ Empty)
#synth ContMDiffCovariantDerivative (CovariantDerivative.trivial (I := 𝓘(ℝ)) (M := ℝ) ℝ) ∞
