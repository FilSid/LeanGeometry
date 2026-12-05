module

public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.SetTheory.Cardinal.NatCard

/-! # Connected components of material cuts

The map from the components of a cut to those of the material surface covers
every ambient material component meeting the inner region, when the cut
contains that region. Compact locally connected cuts have finitely many
components. This gives the component-count inequality used in (10).
-/

public section

namespace LeanGeometry.Ilmanen1995

open Set Metric

variable {M : Type*} [TopologicalSpace M]

/-- The number of components in the material surface that meet the inner set
is bounded by the number of components of any cut that contains it. -/
theorem encard_components_meeting_le {inner cut : Set M} (h : inner ⊆ cut) :
    (ConnectedComponents.mk '' inner).encard ≤ ENat.card (ConnectedComponents cut) := by
  let f : ConnectedComponents cut → ConnectedComponents M :=
    Continuous.connectedComponentsMap (continuous_subtype_val : Continuous ((↑) : cut → M))
  have hsubset : ConnectedComponents.mk '' inner ⊆ range f := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨ConnectedComponents.mk (⟨p, h hp⟩ : cut), rfl⟩
  refine (encard_mono hsubset).trans ?_
  simpa only [image_univ, encard_univ] using encard_image_le f univ

/-- If the containing cut is compact and locally connected, the components
meeting the inner set are finite and their ordinary count is bounded by the
number of cut components. -/
theorem finite_components_meeting_and_ncard_le {inner cut : Set M}
    [LocallyConnectedSpace cut] (h : inner ⊆ cut) (hc : IsCompact cut) :
    (ConnectedComponents.mk '' inner).Finite ∧
      (ConnectedComponents.mk '' inner).ncard ≤ Nat.card (ConnectedComponents cut) := by
  have : CompactSpace cut := isCompact_iff_compactSpace.mp hc
  have hcard := encard_components_meeting_le h
  rw [ENat.card_eq_coe_natCard] at hcard
  refine ⟨finite_of_encard_le_coe hcard, ?_⟩
  simpa only [ncard_def, ENat.toNat_natCast] using
    ENat.toNat_le_toNat hcard (ENat.natCast_ne_top _)

/-- A proper map into an open ball has compact material cuts over strictly
smaller closed balls. Given the half-space atlas of the cut, the number of
material components meeting the inner ball is bounded by the number of cut
components. -/
theorem finite_components_meeting_ball_and_ncard_le
    {E : Type*} [PseudoMetricSpace E] [ProperSpace E] {x : E} {a r R : ℝ}
    {F : M → ball x R} (hF : IsProperMap F) (har : a ≤ r) (hrR : r < R)
    [ChartedSpace (EuclideanHalfSpace 2)
      ((fun p ↦ (F p : E)) ⁻¹' closedBall x r : Set M)] :
    (ConnectedComponents.mk '' ((fun p ↦ (F p : E)) ⁻¹' ball x a)).Finite ∧
      (ConnectedComponents.mk '' ((fun p ↦ (F p : E)) ⁻¹' ball x a)).ncard ≤
        Nat.card (ConnectedComponents ((fun p ↦ (F p : E)) ⁻¹' closedBall x r : Set M)) := by
  have : LocallyConnectedSpace ((fun p ↦ (F p : E)) ⁻¹' closedBall x r : Set M) :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) _
  refine finite_components_meeting_and_ncard_le
    (preimage_mono ((ball_subset_ball har).trans ball_subset_closedBall)) ?_
  change IsCompact (F ⁻¹' (((↑) : ball x R → E) ⁻¹' closedBall x r))
  apply hF.isCompact_preimage
  exact Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall x r)
    ((closedBall_subset_ball hrR).trans_eq Subtype.range_coe.symm)

end LeanGeometry.Ilmanen1995
