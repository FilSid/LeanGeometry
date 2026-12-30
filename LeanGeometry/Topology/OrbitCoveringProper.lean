module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Covering.Basic
import LeanGeometry.Topology.OrbitCoveringLift
import LeanGeometry.Topology.ProperOpenFiber
import Mathlib.Topology.LocalAtTarget
import TauCeti.Topology.Homotopy.Covering

/-! # Stabilizers on closed covering maps

Over a connected component of a fixed locus, the image of the moved points
is both open and closed. A common fixed point in that component then excludes
any moved lifts. This argument also applies to nonregular finite coverings.
-/

public section
namespace LeanGeometry
open Set

variable {G E X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace E]
    [TopologicalSpace X] [MulAction G X] {p : E → X}

/-- For an equivariant closed covering a stabilizer element fixes every lift
if its fixed component contains a point fixed by the whole connected group. -/
theorem smul_eq_self_of_isClosedMap_cover [PreconnectedSpace G]
    [MulAction G E] [ContinuousSMul G E]
    (hp : IsCoveringMap p) (hc : IsClosedMap p) (heq : ∀ (g : G) y, p (g • y) = g • p y)
    (g : G) (y : E)
    (h : ∃ x ∈ connectedComponentIn {z : X | g • z = z} (p y), ∀ a : G, a • x = x) :
    g • y = y := by
  let s := connectedComponentIn {z : X | g • z = z} (p y)
  let r := s.restrictPreimage p
  let U := {w : p ⁻¹' s | g • (w : E) = w}
  have he : p ∘ (fun w : p ⁻¹' s ↦ g • (w : E)) = p ∘ Subtype.val := by
    funext w
    exact (heq g w).trans (connectedComponentIn_subset _ _ w.2)
  have hg : Continuous (fun w : p ⁻¹' s ↦ g • (w : E)) :=
    continuous_const.smul continuous_subtype_val
  have hu : IsClopen U :=
    ⟨hp.isSeparatedMap.isClosed_eqLocus hg continuous_subtype_val he,
      hp.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus hg continuous_subtype_val he⟩
  have hv : IsClopen (r '' Uᶜ) :=
    ⟨hc.restrictPreimage s _ hu.compl.1, (hp.restrictPreimage s).isOpenMap _ hu.compl.2⟩
  let : PreconnectedSpace s :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  obtain ⟨x, hx, hfix⟩ := h
  have hy : p y ∈ s := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨x, hx⟩)
  by_contra hm
  have hall := hv.eq_univ ⟨_, ⟨⟨y, hy⟩, hm, rfl⟩⟩
  obtain ⟨z, hz, hzx⟩ : (⟨x, hx⟩ : s) ∈ r '' Uᶜ := hall.symm ▸ mem_univ _
  have he' : p z = x := congrArg Subtype.val hzx
  apply hz
  refine (hp.const_of_comp (continuous_id.smul (continuous_const (y := (z : E))))
    (fun a b ↦ ?_) g 1).trans (one_smul G _)
  change p (a • (z : E)) = p (b • (z : E))
  rw [heq, heq, he', hfix, hfix]

/-- If each stabilizer fixes a component meeting the common fixed set, the group
action lifts to any connected closed covering with unchanged stabilizers. -/
theorem exists_continuousSMul_lift_of_isClosedMap_cover
    [PathConnectedSpace G] [LocallyPathConnectedSpace G] [ContinuousSMul G X]
    [PreconnectedSpace X] [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) (hc : IsClosedMap p)
    (hcomp : ∀ (g : G) (x : X), g • x = x →
      ∃ z ∈ connectedComponentIn {w : X | g • w = w} x, ∀ a : G, a • z = z) :
    ∃ _ : MulAction G E, ContinuousSMul G E ∧
      (∀ (g : G) y, p (g • y) = g • p y) ∧ ∀ (g : G) y, g • p y = p y → g • y = y := by
  obtain ⟨y⟩ := (inferInstance : Nonempty E)
  obtain ⟨x, -, hfix⟩ := hcomp 1 (p y) (one_smul _ _)
  obtain ⟨z, rfl⟩ := surjective_of_isClosedMap_isOpenMap hc hp.isOpenMap x
  obtain ⟨act, ha, he⟩ := exists_continuousSMul_lift_of_fixedPoint hp z hfix
  exact ⟨act, ha, he, fun g w hw ↦ smul_eq_self_of_isClosedMap_cover hp hc he g w
    (hcomp g _ hw)⟩

end LeanGeometry
