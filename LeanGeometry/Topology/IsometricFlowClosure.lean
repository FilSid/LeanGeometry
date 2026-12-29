module

public import Mathlib.Algebra.Group.Action.Faithful
public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Topology.MetricSpace.ProperSpace
public import TauCeti.Topology.MetricSpace.Isometry.Group
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Compact closure of an isometric flow

This is the topological part of the closure construction in Sun–Zhang,
§3. The action is by isometric equivalences with the compact-open topology.
Compactness of each orbit closure suffices, even without a common fixed
point or properness. No Lie group structure is asserted.
-/

public section

namespace LeanGeometry

open Set

variable {T X : Type*} [TopologicalSpace T]

section IsometricFlow

variable [AddGroup T] [EMetricSpace X] (Φ : Flow T X) (hi : ∀ t, Isometry (Φ t))

/-- The time maps of an isometric flow as a group homomorphism. -/
@[expose] def isometricFlowHom : Multiplicative T →* (X ≃ᵢ X) where
  toFun t := { (Φ.toHomeomorph t.toAdd).toEquiv with isometry_toFun := hi t.toAdd }
  map_one' := IsometryEquiv.ext (Φ.map_zero_apply)
  map_mul' s t := IsometryEquiv.ext (Φ.map_add s.toAdd t.toAdd)

@[simp]
theorem isometricFlowHom_apply (t : Multiplicative T) (x : X) :
    isometricFlowHom Φ hi t x = Φ t.toAdd x := rfl

theorem continuous_isometricFlowHom : Continuous (isometricFlowHom Φ hi) :=
  IsometryEquiv.continuous_iff.mpr fun _ ↦ Φ.continuous continuous_toAdd continuous_const

/-- Closure of the time maps inside the isometry group of the space. -/
@[expose] def isometricFlowClosure : Subgroup (X ≃ᵢ X) :=
  (isometricFlowHom Φ hi).range.topologicalClosure

namespace isometricFlowClosure

instance instMulAction : MulAction (isometricFlowClosure Φ hi) X where
  smul g x := g.val x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem smul_eq_apply (g : isometricFlowClosure Φ hi) (x : X) :
    g • x = g.val x := rfl

instance instContinuousSMul : ContinuousSMul (isometricFlowClosure Φ hi) X where
  continuous_smul := (continuous_subtype_val.comp continuous_fst).eval continuous_snd

instance instIsIsometricSMul : IsIsometricSMul (isometricFlowClosure Φ hi) X where
  isometry_smul g := g.val.isometry

instance instFaithfulSMul : FaithfulSMul (isometricFlowClosure Φ hi) X where
  eq_of_smul_eq_smul h := Subtype.ext (IsometryEquiv.ext h)

/-- The time homomorphism with codomain restricted to the closure. -/
@[expose] def time : Multiplicative T →* isometricFlowClosure Φ hi :=
  (isometricFlowHom Φ hi).codRestrict _ fun t ↦ subset_closure (mem_range_self t)

@[simp]
theorem time_smul (t : Multiplicative T) (x : X) :
    time Φ hi t • x = Φ t.toAdd x := rfl

theorem continuous_time : Continuous (time Φ hi) :=
  (continuous_isometricFlowHom Φ hi).subtype_mk _

theorem denseRange_time : DenseRange (time Φ hi) := by
  apply Topology.IsInducing.subtypeVal.dense_iff.mpr
  intro g
  rw [← range_comp]
  exact g.property

instance instConnectedSpace [ConnectedSpace T] : ConnectedSpace (isometricFlowClosure Φ hi) := by
  let : ConnectedSpace (Multiplicative T) := ‹ConnectedSpace T›
  exact isConnected_iff_connectedSpace.mp (isConnected_range
    (continuous_isometricFlowHom Φ hi)).closure

/-- All limit isometries preserve continuous invariants of the original flow. -/
theorem invariant {Y : Type*} [TopologicalSpace Y] [T1Space Y] {f : X → Y}
    (hf : Continuous f) (h : ∀ t x, f (Φ t x) = f x) (g : isometricFlowClosure Φ hi) (x : X) :
    f (g • x) = f x := by
  refine (denseRange_time Φ hi).induction_on (p := fun k ↦ f (k • x) = f x) g ?_
    (fun t ↦ h t.toAdd x)
  exact isClosed_singleton.preimage (hf.comp (continuous_id.smul continuous_const))

theorem fixed {x : X} (hx : ∀ t, Φ t x = x) (g : isometricFlowClosure Φ hi) :
    g • x = x :=
  (denseRange_time Φ hi).induction_on (p := fun k ↦ k • x = x) g
    (isClosed_eq (continuous_id.smul continuous_const) continuous_const) fun t ↦ hx t.toAdd

/-- Commutation with any given continuous self-map passes to the closure. -/
theorem commute {f : X → X} (hf : Continuous f) (h : ∀ t, Function.Commute f (Φ t))
    (g : isometricFlowClosure Φ hi) : Function.Commute f (g • ·) := by
  intro x
  exact (denseRange_time Φ hi).induction_on (p := fun k ↦ f (k • x) = k • f x) g
    (isClosed_eq (hf.comp (continuous_id.smul continuous_const))
      (continuous_id.smul continuous_const)) fun t ↦ h t.toAdd x

end isometricFlowClosure

end IsometricFlow

instance isometricFlowClosure.instIsMulCommutative [AddCommGroup T] [EMetricSpace X]
    (Φ : Flow T X) (hi : ∀ t, Isometry (Φ t)) : IsMulCommutative (isometricFlowClosure Φ hi) :=
  Subgroup.isMulCommutative_topologicalClosure (isometricFlowHom Φ hi).range

namespace isometricFlowClosure

variable [AddGroup T]

section Compact

variable [EMetricSpace X] (Φ : Flow T X) (hi : ∀ t, Isometry (Φ t))

include hi in
/-- Every pointwise limit is onto by surjectivity on each compact orbit closure. -/
private theorem pointwise_limit_mem_range (hc : ∀ x, IsCompact (closure (Φ.orbit x))) :
    closure (range Φ.toFun) ⊆ range ((⇑) : (X ≃ᵢ X) → X → X) := by
  rintro f hf
  have hfi : Isometry f := by
    intro x y
    have he : EqOn (fun g : X → X ↦ edist (g x) (g y)) (fun _ ↦ edist x y) (range Φ.toFun) := by
      rintro _ ⟨t, rfl⟩
      exact hi t x y
    exact he.closure ((continuous_apply x).edist (continuous_apply y)) continuous_const hf
  have hfs : Function.Surjective f := by
    intro x
    have hm : MapsTo f (closure (Φ.orbit x)) (closure (Φ.orbit x)) := by
      refine Set.MapsTo.closure_left ?_ hfi.continuous isClosed_closure
      intro y hy
      have he : MapsTo (fun g : X → X ↦ g y) (range Φ.toFun) (Φ.orbit x) := by
        rintro _ ⟨t, rfl⟩
        exact Φ.isInvariant_orbit x t hy
      exact he.closure (continuous_apply y) hf
    let : CompactSpace (closure (Φ.orbit x)) := isCompact_iff_compactSpace.mp (hc x)
    have hr : Isometry (hm.restrict _ _ _) := fun y z ↦ hfi y.val z.val
    obtain ⟨y, hy⟩ := hr.surjective_of_compactSpace ⟨x, subset_closure (Φ.mem_orbit_self x)⟩
    exact ⟨y.val, congrArg Subtype.val hy⟩
  exact ⟨{ toEquiv := Equiv.ofBijective f ⟨hfi.injective, hfs⟩, isometry_toFun := hfi }, rfl⟩

/-- When all orbit closures are compact, the closure in the isometry group
captures all pointwise limits in the full function space. -/
theorem image_coe_eq_closure (hc : ∀ x, IsCompact (closure (Φ.orbit x))) :
    ((⇑) : (X ≃ᵢ X) → X → X) '' (isometricFlowClosure Φ hi : Set (X ≃ᵢ X)) =
      closure (range Φ.toFun) := by
  change _ '' closure (range (isometricFlowHom Φ hi)) = _
  rw [IsometryEquiv.isInducing_coe.closure_eq_preimage_closure_image, ← range_comp]
  exact image_preimage_eq_of_subset (pointwise_limit_mem_range Φ hi hc)

/-- An isometric flow has compact group closure precisely when every
orbit has compact closure. -/
theorem compactSpace_iff :
    CompactSpace (isometricFlowClosure Φ hi) ↔ ∀ x, IsCompact (closure (Φ.orbit x)) := by
  constructor
  · intro h x
    have he : Continuous fun g : isometricFlowClosure Φ hi ↦ g • x :=
      continuous_id.smul continuous_const
    apply (isCompact_range he).closure_of_subset
    rintro _ ⟨t, rfl⟩
    exact ⟨time Φ hi (Multiplicative.ofAdd t), rfl⟩
  · intro hc
    apply isCompact_iff_compactSpace.mp
    rw [IsometryEquiv.isInducing_coe.isCompact_iff, image_coe_eq_closure Φ hi hc]
    apply (isCompact_pi_infinite hc).closure_of_subset
    rintro _ ⟨t, rfl⟩ x
    exact subset_closure (Φ.mem_orbit x t)

/-- A flow preserving a function with compact fibers has compact group closure.
In particular this applies to a proper invariant exhaustion. -/
theorem compactSpace_of_isCompact_fiber {Y : Type*} {f : X → Y}
    (hc : ∀ y, IsCompact (f ⁻¹' {y})) (h : ∀ t x, f (Φ t x) = f x) :
    CompactSpace (isometricFlowClosure Φ hi) := by
  refine (compactSpace_iff Φ hi).mpr fun x ↦ (hc (f x)).closure_of_subset ?_
  rintro _ ⟨t, rfl⟩
  exact h t x

end Compact

/-- A common fixed point traps each orbit on a compact sphere. -/
theorem compactSpace_of_fixed [MetricSpace X] [ProperSpace X]
    (Φ : Flow T X) (hi : ∀ t, Isometry (Φ t)) {p : X} (hp : ∀ t, Φ t p = p) :
    CompactSpace (isometricFlowClosure Φ hi) := by
  refine compactSpace_of_isCompact_fiber Φ hi (f := fun x ↦ dist x p)
    (isCompact_sphere p) fun t x ↦ ?_
  simpa only [hp t] using (hi t).dist_eq x p

end isometricFlowClosure

end LeanGeometry
