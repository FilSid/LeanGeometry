module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.Covering.Quotient
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Topology.Homotopy.Covering

/-! # Descent of a covering to orbit spaces

The topological step of Sun–Zhang, Proposition 3.10. No freeness of the
compact group action is required. Stabilizers must fix every lift of the
point they fix, including elements representing shorter orbit periods.
-/

public section

namespace LeanGeometry

open MulAction Set Topology

variable {G E X : Type*} [Group G] [MulAction G E] [MulAction G X] {p : E →[G] X}

/-- The stabilizer condition is equivalent to preserving each orbit
injectively. It does not require the orbits to be free. -/
theorem injOn_orbit_iff_stabilizer :
    (∀ y, InjOn p (orbit G y)) ↔ (∀ (g : G) y, g • p y = p y → g • y = y) := by
  constructor
  · intro h g y he
    exact h y ⟨g, rfl⟩ (mem_orbit_self y) ((p.map_smul g y).trans he)
  · intro h y z hz w hw he
    obtain ⟨g, hg⟩ := show z ∈ orbit G w from (orbit_eq_iff.mpr hw).symm ▸ hz
    subst z
    exact h g w ((p.map_smul g w).symm.trans he)

/-- The orbit projection restricts to a bijection of every fiber
with the corresponding fiber after descent. -/
theorem bijOn_fiber_orbitQuotient
    (hfix : ∀ (g : G) y, g • p y = p y → g • y = y) (x : X) :
    BijOn (Quotient.mk (orbitRel G E)) (p ⁻¹' {x})
      (p.orbitRelQuotientMap ⁻¹' {Quotient.mk (orbitRel G X) x}) := by
  refine ⟨fun y hy ↦ (p.orbitRelQuotientMap_mk y).trans
    (congrArg (Quotient.mk (orbitRel G X)) (show p y = x from hy)), ?_, ?_⟩
  · intro y hy z hz h
    exact (injOn_orbit_iff_stabilizer.mpr hfix z) (Quotient.exact h)
      (mem_orbit_self z) ((show p y = x from hy).trans (show p z = x from hz).symm)
  · rintro ⟨y⟩ hy
    obtain ⟨g, hg⟩ := orbitRel_apply.mp (Quotient.exact
      ((p.orbitRelQuotientMap_mk y).symm.trans hy).symm)
    exact ⟨g • y, (p.map_smul g y).trans hg, orbitRel.Quotient.quotient_smul_eq⟩

variable [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace G] [ContinuousSMul G E]

section Connected

variable [PreconnectedSpace G] {D : Type*} [Group D] [MulAction D E]

/-- A connected group acting equivariantly on a covering commutes with
the action of the group of sheets, by uniqueness of lifts. -/
theorem smul_comm_of_quotientCoveringMap (hp : IsQuotientCoveringMap p D)
    (d : D) (g : G) (y : E) : d • g • y = g • d • y := by
  apply congrFun (hp.isCoveringMap.eq_of_comp_eq
    ((hp.continuous_const_smul d).comp (continuous_id.smul (continuous_const (y := y))))
    (continuous_id.smul (continuous_const (y := d • y))) _ 1 _) g
  · funext a
    change p (d • a • y) = p (a • d • y)
    rw [hp.map_smul, p.map_smul, p.map_smul, hp.map_smul]
  · change d • (1 : G) • y = (1 : G) • d • y
    rw [one_smul, one_smul]

/-- A stabilizer element fixes all lifts if the connected component
of its fixed locus through the point contains a global fixed point.
For instance a gradient trajectory within that locus need only have
a global fixed point in its closure. -/
theorem smul_eq_self_of_connectedComponentIn_fixedPoints (hp : IsQuotientCoveringMap p D)
    (g : G) (y : E)
    (h : ∃ x ∈ connectedComponentIn {z : X | g • z = z} (p y), ∀ a : G, a • x = x) :
    g • y = y := by
  let s := connectedComponentIn {z : X | g • z = z} (p y)
  let r := s.restrictPreimage p
  let U := {w : p ⁻¹' s | g • (w : E) = w}
  have he : p ∘ (fun w : p ⁻¹' s ↦ g • (w : E)) = p ∘ Subtype.val := by
    funext w
    exact (p.map_smul g w).trans (connectedComponentIn_subset _ _ w.2)
  have hc : Continuous (fun w : p ⁻¹' s ↦ g • (w : E)) :=
    continuous_const.smul continuous_subtype_val
  have hu : IsClopen U :=
    ⟨hp.isCoveringMap.isSeparatedMap.isClosed_eqLocus hc continuous_subtype_val he,
      hp.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus hc continuous_subtype_val he⟩
  have hsat : r ⁻¹' (r '' U) = U := by
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro z ⟨w, hw, hz⟩
    obtain ⟨d, hd⟩ := hp.apply_eq_iff_mem_orbit.mp
      (show p z = p w from congrArg Subtype.val hz.symm)
    change g • (z : E) = z
    rw [← hd, ← smul_comm_of_quotientCoveringMap hp, show g • (w : E) = w from hw]
  have hq := (hp.isCoveringMap.restrictPreimage s).isQuotientMap
    (s.restrictPreimage_surjective hp.surjective)
  have hv : IsClopen (r '' U) := hq.isClopen_preimage.mp (hsat.symm ▸ hu)
  let : PreconnectedSpace s :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  obtain ⟨x, hx, hfix⟩ := h
  obtain ⟨z, hz⟩ := hp.surjective x
  have hz' : g • z = z := by
    refine (hp.isCoveringMap.const_of_comp (continuous_id.smul (continuous_const (y := z)))
      (fun a b ↦ ?_) g 1).trans (one_smul G z)
    change p (a • z) = p (b • z)
    rw [p.map_smul, p.map_smul, hz, hfix, hfix]
  have hall := hv.eq_univ ⟨_, ⟨z, show p z ∈ s by rw [hz]; exact hx⟩, hz', rfl⟩
  have hy : p y ∈ s := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨x, hx⟩)
  change (⟨y, hy⟩ : p ⁻¹' s) ∈ U
  rw [← hsat, hall, preimage_univ]
  trivial

end Connected

variable [T2Space X] [CompactSpace G] [ContinuousInv G] [ContinuousConstSMul G X]

/-- An equivariant local homeomorphism preserving stabilizers descends
to a local homeomorphism. A whole compact orbit fits in one injectivity
neighborhood, which can then be shrunk to an invariant open set. -/
theorem isLocalHomeomorph_orbitRelQuotientMap (hp : IsLocalHomeomorph p)
    (hfix : ∀ (g : G) y, g • p y = p y → g • y = y) :
    IsLocalHomeomorph p.orbitRelQuotientMap := by
  let q := Quotient.mk (orbitRel G E)
  have hq : IsOpenQuotientMap q := isOpenQuotientMap_quotientMk
  have hc : IsClosedMap q := MulAction.isClosedMap_quotient
  have hr : IsOpenQuotientMap (Quotient.mk (orbitRel G X)) := isOpenQuotientMap_quotientMk
  have hcont : Continuous p.orbitRelQuotientMap :=
    hq.continuous_comp_iff.mp (p.orbitRelQuotientMap_comp_mk.symm ▸
      hr.continuous.comp hp.continuous)
  have hopen : IsOpenMap p.orbitRelQuotientMap :=
    hq.isOpenMap_iff.mpr (p.orbitRelQuotientMap_comp_mk.symm ▸ hr.isOpenMap.comp hp.isOpenMap)
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  rintro ⟨y⟩
  have hk : IsCompact (orbit G y) := isCompact_range (continuous_id.smul continuous_const)
  obtain ⟨U, hU, hsub, hinj⟩ := (injOn_orbit_iff_stabilizer.mpr hfix y).exists_isOpen_superset
    hk (fun _ _ ↦ hp.continuous.continuousAt) fun z _ ↦ by
      obtain ⟨V, ho, hz, hi⟩ := hp.isLocallyInjective z
      exact ⟨V, ho.mem_nhds hz, hi⟩
  let V := (q '' Uᶜ)ᶜ
  have ho : IsOpen V := (hc _ hU.isClosed_compl).isOpen_compl
  have hmem : q y ∈ V := by
    rintro ⟨z, hz, h⟩
    exact hz (hsub (Quotient.exact h))
  have hVU : ∀ z, q z ∈ V → z ∈ U :=
    fun z hz ↦ Classical.byContradiction fun hn ↦ hz ⟨z, hn, rfl⟩
  refine ⟨V, ho.mem_nhds hmem, .of_continuous_injective_isOpenMap
    (hcont.comp continuous_subtype_val) ?_ (hopen.comp ho.isOpenMap_subtype_val)⟩
  rintro ⟨⟨z⟩, hz⟩ ⟨⟨w⟩, hw⟩ h
  obtain ⟨g, hg⟩ := orbitRel_apply.mp (Quotient.exact
    ((p.orbitRelQuotientMap_mk z).symm.trans (h.trans (p.orbitRelQuotientMap_mk w))))
  have hgw : q (g • w) = q w := orbitRel.Quotient.quotient_smul_eq
  have he := hinj (hVU (g • w) (hgw.symm ▸ hw)) (hVU z hz) ((p.map_smul g w).trans hg)
  exact Subtype.ext (congrArg q he.symm |>.trans hgw)

/-- A regular covering descends under a commuting compact group action
preserving stabilizers. The group of sheets need not be finite. -/
theorem isCoveringMap_orbitRelQuotientMap {D : Type*} [Group D] [MulAction D E]
    (hp : IsQuotientCoveringMap p D)
    (hcomm : ∀ (d : D) (g : G) (y : E), d • g • y = g • d • y)
    (hfix : ∀ (g : G) y, g • p y = p y → g • y = y) :
    IsCoveringMap p.orbitRelQuotientMap := by
  let q := Quotient.mk (orbitRel G E)
  have hq : IsOpenQuotientMap q := isOpenQuotientMap_quotientMk
  have hl := isLocalHomeomorph_orbitRelQuotientMap hp.isLocalHomeomorph hfix
  let : MulAction D (orbitRel.Quotient G E) := {
    smul d := Quotient.map (d • ·) fun _ _ h ↦ by
      obtain ⟨g, rfl⟩ := orbitRel_apply.mp h
      exact orbitRel_apply.mpr ⟨g, (hcomm d g _).symm⟩
    one_smul := by rintro ⟨y⟩; exact congrArg q (one_smul D y)
    mul_smul := by rintro d e ⟨y⟩; exact congrArg q (mul_smul d e y) }
  have hsurj : Function.Surjective p.orbitRelQuotientMap := by
    rintro ⟨x⟩
    obtain ⟨y, rfl⟩ := hp.surjective x
    exact ⟨q y, p.orbitRelQuotientMap_mk y⟩
  have hmap (d : D) (u : orbitRel.Quotient G E) :
      p.orbitRelQuotientMap (d • u) = p.orbitRelQuotientMap u := by
    obtain ⟨y⟩ := u
    exact (p.orbitRelQuotientMap_mk (d • y)).trans
      ((congrArg (Quotient.mk (orbitRel G X)) (hp.map_smul d)).trans
        (p.orbitRelQuotientMap_mk y).symm)
  suffices IsQuotientCoveringMap p.orbitRelQuotientMap D from this.isCoveringMap
  refine ⟨hl.isOpenMap.isQuotientMap hl.continuous hsurj,
    ⟨fun d ↦ hq.continuous_comp_iff.mp (hq.continuous.comp (hp.continuous_const_smul d))⟩,
    ?_, ?_⟩
  · rintro ⟨z⟩ ⟨w⟩
    constructor
    · intro h
      obtain ⟨g, hg⟩ := orbitRel_apply.mp (Quotient.exact
        ((p.orbitRelQuotientMap_mk z).symm.trans (h.trans (p.orbitRelQuotientMap_mk w))))
      obtain ⟨d, hd⟩ := hp.apply_eq_iff_mem_orbit.mp ((p.map_smul g w).trans hg).symm
      have hqg : q (g • d • w) = q (d • w) := orbitRel.Quotient.quotient_smul_eq
      exact ⟨d, hqg.symm.trans (congrArg q ((hcomm d g w).symm.trans hd))⟩
    · rintro ⟨d, hd⟩
      exact (congrArg p.orbitRelQuotientMap hd.symm).trans (hmap d (q w))
  · intro u
    obtain ⟨U, ho, hu, hi⟩ := hl.isLocallyInjective u
    refine ⟨U, ho.mem_nhds hu, ?_⟩
    rintro d ⟨_, ⟨⟨z⟩, hz, rfl⟩, hd⟩
    have he : q (d • z) = q z := hi hd hz (hmap d (q z))
    have hdz := (bijOn_fiber_orbitQuotient hfix (p z)).injOn
      (show d • z ∈ p ⁻¹' {p z} from hp.map_smul d) (show z ∈ p ⁻¹' {p z} from rfl) he
    let := hp.isCancelSMul
    exact IsCancelSMul.right_cancel d 1 z (hdz.trans (one_smul D z).symm)

/-- On a path connected total space, a simply connected reduced base
forces a regular covering to be one-sheeted. Connectedness of the
acting group gives commutation with the deck transformations. -/
theorem injective_of_simplyConnectedSpace_orbitQuotient
    [PreconnectedSpace G] [PathConnectedSpace E] [SimplyConnectedSpace (orbitRel.Quotient G X)]
    {D : Type*} [Group D] [MulAction D E] (hp : IsQuotientCoveringMap p D)
    (hfix : ∀ (g : G) y, g • p y = p y → g • y = y) :
    Function.Injective p := by
  have hcov := isCoveringMap_orbitRelQuotientMap hp (smul_comm_of_quotientCoveringMap hp) hfix
  intro y z h
  apply (bijOn_fiber_orbitQuotient hfix (p z)).injOn (show y ∈ p ⁻¹' {p z} from h)
    (show z ∈ p ⁻¹' {p z} from rfl)
  apply hcov.eq_of_joined ((PathConnectedSpace.joined y z).map continuous_quot_mk)
  exact (p.orbitRelQuotientMap_mk y).trans
    ((congrArg (Quotient.mk (orbitRel G X)) h).trans (p.orbitRelQuotientMap_mk z).symm)

end LeanGeometry
