module

import DifferentialGeometry.Topology.Simplex.Coordinates
import DifferentialGeometry.Geometry.Operator.Laplacian.Basic
import TauCeti.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex
import TauCeti.Geometry.Convex.ConvexSpace.LocallyPathConnectedSpaceStdSimplex
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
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

-- Tau Ceti supplies the joint action in either order. Qin's action still evaluates pointwise.
section Actions
open Bundle ContMDiffSection
open scoped Manifold ContDiff
variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞ω} {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]

#synth SMul C^n⟮I, M; 𝕜⟯ Cₛ^n⟮I; F, V⟯
#synth Module C^n⟮I, M; 𝕜⟯ Cₛ^n⟮I; F, V⟯
#synth IsScalarTower 𝕜 C^n⟮I, M; 𝕜⟯ Cₛ^n⟮I; F, V⟯
#synth SMulCommClass 𝕜 C^n⟮I, M; 𝕜⟯ Cₛ^n⟮I; F, V⟯

example : (inferInstance : SMul C^n⟮I, M; 𝕜⟯ Cₛ^n⟮I; F, V⟯) = instSMulContMDiffMap := rfl
example : (inferInstance : Module C^n⟮I, M; 𝕜⟯ Cₛ^n⟮I; F, V⟯) = instModuleContMDiffMap := rfl

example (f : C^n⟮I, M; 𝕜⟯) (s : Cₛ^n⟮I; F, V⟯) (x : M) :
    (f • s) x = f x • s x := ContMDiffSection.smul_apply f s x

example (T : Cₛ^n⟮I; F, V⟯ →ₗ[C^n⟮I, M; 𝕜⟯] Cₛ^n⟮I; F, V⟯)
    (f : C^n⟮I, M; 𝕜⟯) (s : Cₛ^n⟮I; F, V⟯) (x : M) :
    T (f • s) x = f x • T s x := by
  rw [map_smul, ContMDiffSection.smul_apply]

example (f : C^n⟮I, M; 𝕜⟯) (s : Cₛ^n⟮I; F, V⟯) :
    ⇑(@SMul.smul _ _ qinInstSMulContMDiffMap f s) = fun x ↦ f x • s x :=
  coe_smulContMDiffMap f s

end Actions

-- Qin provides the model norm until the scoped Riemannian bundle supplies its own.
section Tangent
open Bundle DifferentialGeometry.Geometry.TensorField
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
example (x : M) : (inferInstance : NormedAddCommGroup (TangentSpace I x)) =
    tangentSpaceNormedAddCommGroup x := rfl
example (x : M) : (inferInstance : NormedSpace ℝ (TangentSpace I x)) =
    tangentSpaceNormedSpace x := rfl

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
example (x : M) (v : TangentSpace I x) :
    (inner ℝ v v) = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v

assert_no_sorry DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace
assert_no_sorry DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
end Tangent

open Lean in
run_cmd do
  for (name, expected) in [
      (`ContMDiffSection.qinInstSMulContMDiffMap, 900),
      (`ContMDiffSection.qinInstModuleContMDiffMap, 900),
      (`DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup, 70),
      (`DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace, 70)] do
    let actual ← Elab.Command.liftCoreM (Meta.getInstancePriority? name)
    unless actual == some expected do
      throwError m!"Unexpected priority for {name}, got {actual} and expected {expected}"
