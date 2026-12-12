-- Intentionally omit `module`. A regular client loads private dependencies
-- of both libraries, including the two standard simplex implementations.
import LeanGeometryTests.PaperLibSmoke

open Convexity

-- TauCeti's contraction also covers infinite nonempty index sets.
example : ContractibleSpace (StdSimplex ℝ ℕ) := inferInstance

-- Qin's finite-index proofs remain available under distinct names.
example (I : Type*) [Finite I] [Nonempty I] : ContractibleSpace (StdSimplex ℝ I) :=
  StdSimplex.qinContractibleSpaceOfFinite

example (I : Type*) [Finite I] : LocallyPathConnectedSpace (StdSimplex ℝ I) :=
  StdSimplex.qinLocallyPathConnectedSpaceOfFinite

example : LocallyPathConnectedSpace (StdSimplex ℝ Empty) := inferInstance

assert_no_sorry Convexity.StdSimplex.qinContractibleSpaceOfFinite
assert_no_sorry Convexity.StdSimplex.qinLocallyPathConnectedSpaceOfFinite
assert_no_sorry Convexity.StdSimplex.contractibleSpace
assert_no_sorry Convexity.StdSimplex.locallyPathConnectedSpace
