module

import LeanGeometry.Topology.IsometricFlowClosure
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.isometricFlowClosure Set

variable {T X : Type*} [TopologicalSpace T]

section General

variable [AddGroup T] [EMetricSpace X] (Φ : Flow T X) (hi : ∀ t, Isometry (Φ t))

example (t : Multiplicative T) (x : X) : isometricFlowHom Φ hi t x = Φ t.toAdd x :=
  isometricFlowHom_apply Φ hi t x

example : Continuous (isometricFlowHom Φ hi) := continuous_isometricFlowHom Φ hi

example : isometricFlowClosure Φ hi = (isometricFlowHom Φ hi).range.topologicalClosure := rfl

example : MulAction (isometricFlowClosure Φ hi) X := inferInstance
example : ContinuousSMul (isometricFlowClosure Φ hi) X := inferInstance
example : IsIsometricSMul (isometricFlowClosure Φ hi) X := inferInstance
example : FaithfulSMul (isometricFlowClosure Φ hi) X := inferInstance
example [ConnectedSpace T] : ConnectedSpace (isometricFlowClosure Φ hi) := inferInstance

example (g : isometricFlowClosure Φ hi) (x : X) : g • x = g.val x := smul_eq_apply Φ hi g x

example (t : Multiplicative T) (x : X) : time Φ hi t • x = Φ t.toAdd x := time_smul Φ hi t x
example : Continuous (time Φ hi) := continuous_time Φ hi
example : DenseRange (time Φ hi) := denseRange_time Φ hi

example {Y : Type*} [TopologicalSpace Y] [T1Space Y] {f : X → Y}
    (hf : Continuous f) (h : ∀ t x, f (Φ t x) = f x) (g : isometricFlowClosure Φ hi) (x : X) :
    f (g • x) = f x :=
  invariant Φ hi hf h g x

example {x : X} (hx : ∀ t, Φ t x = x) (g : isometricFlowClosure Φ hi) : g • x = x :=
  fixed Φ hi hx g

example {f : X → X} (hf : Continuous f) (h : ∀ t, Function.Commute f (Φ t))
    (g : isometricFlowClosure Φ hi) : Function.Commute f (g • ·) :=
  commute Φ hi hf h g

example (hc : ∀ x, IsCompact (closure (Φ.orbit x))) :
    ((⇑) : (X ≃ᵢ X) → X → X) '' (isometricFlowClosure Φ hi : Set (X ≃ᵢ X)) =
      closure (range Φ.toFun) :=
  image_coe_eq_closure Φ hi hc

example : CompactSpace (isometricFlowClosure Φ hi) ↔ ∀ x, IsCompact (closure (Φ.orbit x)) :=
  compactSpace_iff Φ hi

example {Y : Type*} {f : X → Y} (hc : ∀ y, IsCompact (f ⁻¹' {y}))
    (h : ∀ t x, f (Φ t x) = f x) :
    CompactSpace (isometricFlowClosure Φ hi) :=
  compactSpace_of_isCompact_fiber Φ hi hc h

end General

example [AddCommGroup T] [EMetricSpace X] (Φ : Flow T X) (hi : ∀ t, Isometry (Φ t)) :
    IsMulCommutative (isometricFlowClosure Φ hi) := inferInstance

example [AddGroup T] [MetricSpace X] [ProperSpace X] (Φ : Flow T X)
    (hi : ∀ t, Isometry (Φ t)) {p : X} (hp : ∀ t, Φ t p = p) :
    CompactSpace (isometricFlowClosure Φ hi) :=
  compactSpace_of_fixed Φ hi hp

-- The real flow used in the isotropy construction.
example [MetricSpace X] [ProperSpace X] (Φ : Flow ℝ X) (hi : ∀ t, Isometry (Φ t))
    {p : X} (hp : ∀ t, Φ t p = p) :
    CompactSpace (isometricFlowClosure Φ hi) ∧ ConnectedSpace (isometricFlowClosure Φ hi) ∧
    IsTopologicalGroup (isometricFlowClosure Φ hi) ∧ T2Space (isometricFlowClosure Φ hi) ∧
    IsMulCommutative (isometricFlowClosure Φ hi) ∧
    Continuous (fun z : (isometricFlowClosure Φ hi) × X ↦ z.1 • z.2) ∧
    ∀ (g : isometricFlowClosure Φ hi) (x y : X), dist (g • x) (g • y) = dist x y :=
  ⟨compactSpace_of_fixed Φ hi hp, inferInstance, inferInstance, inferInstance, inferInstance,
    continuous_smul, fun g ↦ (isometry_smul X g).dist_eq⟩

assert_no_sorry LeanGeometry.isometricFlowHom
assert_no_sorry LeanGeometry.isometricFlowHom_apply
assert_no_sorry LeanGeometry.continuous_isometricFlowHom
assert_no_sorry LeanGeometry.isometricFlowClosure
assert_no_sorry LeanGeometry.isometricFlowClosure.instMulAction
assert_no_sorry LeanGeometry.isometricFlowClosure.smul_eq_apply
assert_no_sorry LeanGeometry.isometricFlowClosure.instContinuousSMul
assert_no_sorry LeanGeometry.isometricFlowClosure.instIsIsometricSMul
assert_no_sorry LeanGeometry.isometricFlowClosure.instFaithfulSMul
assert_no_sorry LeanGeometry.isometricFlowClosure.instConnectedSpace
assert_no_sorry LeanGeometry.isometricFlowClosure.instIsMulCommutative
assert_no_sorry LeanGeometry.isometricFlowClosure.time
assert_no_sorry LeanGeometry.isometricFlowClosure.time_smul
assert_no_sorry LeanGeometry.isometricFlowClosure.continuous_time
assert_no_sorry LeanGeometry.isometricFlowClosure.denseRange_time
assert_no_sorry LeanGeometry.isometricFlowClosure.invariant
assert_no_sorry LeanGeometry.isometricFlowClosure.fixed
assert_no_sorry LeanGeometry.isometricFlowClosure.commute
assert_no_sorry LeanGeometry.isometricFlowClosure.image_coe_eq_closure
assert_no_sorry LeanGeometry.isometricFlowClosure.compactSpace_iff
assert_no_sorry LeanGeometry.isometricFlowClosure.compactSpace_of_isCompact_fiber
assert_no_sorry LeanGeometry.isometricFlowClosure.compactSpace_of_fixed
