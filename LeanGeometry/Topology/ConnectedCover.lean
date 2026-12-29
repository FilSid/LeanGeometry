module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Algebra.ProperAction.Slice

/-! # Connected covers of simply connected spaces

Lifting the identity on the base produces a global section. Connectedness of the total
space makes the section a two-sided inverse. In particular a free group action realizing
such a covering has trivial group.
-/

public section

open Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : Y → X}

/-- A connected covering of a simply connected, locally path connected space is a
homeomorphism. No separation or finiteness assumption is needed. -/
theorem IsCoveringMap.isHomeomorph_of_simplyConnectedSpace [ConnectedSpace Y]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (hp : IsCoveringMap p) :
    IsHomeomorph p := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨s, ⟨hy, hs⟩, _⟩ := hp.existsUnique_continuousMap_lifts (ContinuousMap.id X) (p y) y rfl
  have h : s ∘ p = id :=
    hp.eq_of_comp_eq (s.continuous.comp hp.continuous) continuous_id
      (funext fun z ↦ congrFun hs (p z)) y hy
  exact isHomeomorph_iff_exists_inverse.mpr
    ⟨hp.continuous, s, congrFun h, congrFun hs, s.continuous⟩

variable {G : Type*} [Group G] [MulAction G Y]

/-- A group realizing a connected quotient covering of a simply connected, locally path
connected space is trivial. -/
theorem IsQuotientCoveringMap.subsingleton_of_simplyConnectedSpace [ConnectedSpace Y]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (hp : IsQuotientCoveringMap p G) :
    Subsingleton G := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  let := hp.isCancelSMul
  have hinj := hp.isCoveringMap.isHomeomorph_of_simplyConnectedSpace.injective
  exact ⟨fun g h ↦ IsCancelSMul.right_cancel g h y
    (hinj ((hp.map_smul g).trans (hp.map_smul h).symm))⟩

/-- A free proper action of a discrete group gives a covering for any quotient map
whose fibers are the orbits. -/
theorem Topology.IsQuotientMap.isQuotientCoveringMap_of_properSMul
    [TopologicalSpace G] [DiscreteTopology G] [ProperSMul G Y] [IsCancelSMul G Y]
    (hp : IsQuotientMap p) (horbit : ∀ {y z}, p y = p z ↔ y ∈ MulAction.orbit G z) :
    IsQuotientCoveringMap p G where
  __ := hp
  apply_eq_iff_mem_orbit := horbit
  disjoint y := by
    obtain ⟨U, hy, hU⟩ := ProperSMul.exists_nhds_image_smul_eq_self G y
    exact ⟨U, hy, fun g hg ↦ IsCancelSMul.right_cancel g 1 y ((hU g hg).trans (one_smul G y).symm)⟩

/-- A finite group acting freely by homeomorphisms on a Hausdorff space gives a
quotient covering, with no local compactness assumption. -/
theorem Topology.IsQuotientMap.isQuotientCoveringMap_of_finite [Finite G] [T2Space Y]
    [ContinuousConstSMul G Y] [IsCancelSMul G Y]
    (hp : IsQuotientMap p) (horbit : ∀ {y z}, p y = p z ↔ y ∈ MulAction.orbit G z) :
    IsQuotientCoveringMap p G := by
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  let : ContinuousSMul G Y := ⟨continuous_prod_of_discrete_left.mpr continuous_const_smul⟩
  let := TauCeti.properSMul_of_compactSpace G Y
  exact hp.isQuotientCoveringMap_of_properSMul horbit

/-- A connected Hausdorff space admits no nontrivial free finite action with simply
connected, locally path connected orbit space. -/
theorem MulAction.subsingleton_of_simplyConnectedSpace_quotient (G Y : Type*) [Group G]
    [Finite G] [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [MulAction G Y]
    [ContinuousConstSMul G Y] [IsCancelSMul G Y]
    [SimplyConnectedSpace (Quotient (MulAction.orbitRel G Y))]
    [LocallyPathConnectedSpace (Quotient (MulAction.orbitRel G Y))] : Subsingleton G := by
  have hp : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G Y)) G :=
    isQuotientMap_quotient_mk'.isQuotientCoveringMap_of_finite Quotient.eq''
  exact hp.subsingleton_of_simplyConnectedSpace
