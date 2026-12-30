module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Covering.Quotient
import LeanGeometry.Topology.OrbitCovering
import LeanGeometry.Topology.OrbitCoveringLift
import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed
import TauCeti.AlgebraicTopology.UniversalCover.Deck.Quotient.Covering
import TauCeti.Topology.IsLocalHomeomorph

/-! # A covering detected on one invariant level

The topological argument of Sun–Zhang, Proposition 3.10. The ambient
covering supplies the action of the group of sheets even when the
restricted covering is not universal. Stabilizers are tested in the
ambient fixed loci, which may meet the global fixed set off the level.
-/

public section

namespace LeanGeometry

open MulAction Set

variable {G E X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [ContinuousInv G] [TopologicalSpace E] [TopologicalSpace X] [MulAction G X]

/-- A regular equivariant covering is injective if the preimage of one
invariant level is path connected, the reduced level is simply connected
and each stabilizer on the level fixes all points above it. -/
theorem injective_of_simplyConnectedSpace_levelQuotient
    [PreconnectedSpace G] [MulAction G E] [ContinuousSMul G E] [ContinuousConstSMul G X]
    {p : E →[G] X} {D : Type*} [Group D] [MulAction D E]
    (hp : IsQuotientCoveringMap p D) (s : SubMulAction G X) [T2Space s]
    [SimplyConnectedSpace (orbitRel.Quotient G s)] [PathConnectedSpace (p ⁻¹' (s : Set X))]
    (hfix : ∀ (g : G) (y : E), p y ∈ s → g • p y = p y → g • y = y) :
    Function.Injective p := by
  let t := p ⁻¹' (s : Set X)
  let : MulAction G t := SubMulAction.mulAction ⟨t, fun g y hy ↦ by
    change p (g • y) ∈ s
    rw [p.map_smul]
    exact s.smul_mem g hy⟩
  let : ContinuousSMul G t :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  let r : t →[G] s := ⟨(s : Set X).restrictPreimage p,
    fun g y ↦ Subtype.ext (p.map_smul g y)⟩
  let u : SubMulAction D E := ⟨t, fun d y hy ↦ by
    change p (d • y) ∈ s
    rw [hp.map_smul]
    exact hy⟩
  let : MulAction D t := u.mulAction
  have hr : IsQuotientCoveringMap r D := by
    let := hp.toContinuousConstSMul
    let := hp.isCancelSMul
    rw [isQuotientCoveringMap_iff_isCoveringMap_and]
    refine ⟨hp.isCoveringMap.restrictPreimage _, Set.restrictPreimage_surjective _ hp.surjective,
      u.continuousConstSMul, ⟨fun d e y h ↦ IsCancelSMul.right_cancel d e (y : E)
        (congrArg Subtype.val h)⟩, ?_⟩
    intro y z
    constructor
    · intro he
      obtain ⟨d, hd⟩ := hp.apply_eq_iff_mem_orbit.mp
        (show p y = p z from congrArg Subtype.val he)
      exact ⟨d, Subtype.ext hd⟩
    · rintro ⟨d, rfl⟩
      exact Subtype.ext (hp.map_smul d)
  have hinj := injective_of_simplyConnectedSpace_orbitQuotient (p := r) hr
    fun g y he ↦ Subtype.ext (hfix g y y.2 (congrArg Subtype.val he))
  obtain ⟨w⟩ := (inferInstance : Nonempty t)
  intro y z he
  obtain ⟨d, rfl⟩ := hp.apply_eq_iff_mem_orbit.mp he
  let := hr.isCancelSMul
  have hd : d = 1 := IsCancelSMul.right_cancel d 1 w
    ((hinj (hr.map_smul d)).trans (one_smul D w).symm)
  subst d
  exact one_smul D z

/-- A simply connected reduced level detects simple connectivity of the
ambient space. Nonemptiness follows from the quotient, and the component
condition for the identity element supplies a fixed point to lift the action.
Neither finiteness of the sheets nor freeness on the level is needed. -/
theorem simplyConnectedSpace_of_simplyConnectedSpace_orbitQuotient
    [PathConnectedSpace G] [LocallyPathConnectedSpace G] [ContinuousSMul G X]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → X}
    (hp : IsCoveringMap p) (hs : Function.Surjective p) (s : SubMulAction G X)
    [T2Space s] [LocallyPathConnectedSpace s] [SimplyConnectedSpace (orbitRel.Quotient G s)]
    (hpre : IsPreconnected (p ⁻¹' (s : Set X)))
    (hcomp : ∀ (g : G) (x : X), x ∈ s → g • x = x →
      ∃ z ∈ connectedComponentIn {w : X | g • w = w} x, ∀ a : G, a • z = z) :
    SimplyConnectedSpace X := by
  have hreg : TauCeti.Deck.IsRegular p := by
    refine TauCeti.Deck.isRegular_iff_exists_apply_eq.mpr ⟨hs, ?_⟩
    intro y z he
    obtain ⟨d, hd, heq⟩ :=
      hp.exists_homeomorph_comp_eq_of_simplyConnectedSpace hp he (rfl : p z = p z)
    exact ⟨⟨d, heq⟩, hd⟩
  obtain ⟨x⟩ := (nonempty_quotient_iff (orbitRel G s)).mp inferInstance
  obtain ⟨z, -, hfix⟩ := hcomp 1 x x.2 (one_smul G _)
  obtain ⟨w, rfl⟩ := hs z
  obtain ⟨act, hc, heq⟩ := exists_continuousSMul_lift_of_fixedPoint hp w hfix
  let q : E →[G] X := ⟨p, heq⟩
  have hq : IsQuotientCoveringMap q (deck p) := hreg.isQuotientCoveringMap hp
  have hlevel := hp.restrictPreimage (s : Set X)
  let := hlevel.isLocalHomeomorph.locallyPathConnectedSpace
  let : ConnectedSpace (p ⁻¹' (s : Set X)) :=
    isConnected_iff_connectedSpace.mp ⟨Set.Nonempty.preimage ⟨x.val, x.2⟩ hs, hpre⟩
  let : PathConnectedSpace (p ⁻¹' (s : Set X)) := .of_locallyPathConnectedSpace
  have hinj : Function.Injective p := injective_of_simplyConnectedSpace_levelQuotient hq s
    fun g v hv he ↦ smul_eq_self_of_connectedComponentIn_fixedPoints hq g v (hcomp g _ hv he)
  let e := hp.isLocalHomeomorph.toHomeomorphOfBijective ⟨hinj, hs⟩
  exact e.toHomotopyEquiv.simplyConnectedSpace_iff.mp inferInstance

end LeanGeometry
