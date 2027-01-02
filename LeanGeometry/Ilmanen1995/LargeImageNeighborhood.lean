module

public import LeanGeometry.Ilmanen1995.RegularBranchedLocus
public import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

/-! # A uniform lower bound on the size of component images

In the target of the excision on p. 24 of Ilmanen (1995), retain a finite
family of connected open neighborhoods around a compact set. Every added
connected piece meeting the retained set inherits the same lower bound.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Metric Set Topology

universe u

/-- A compact set in an open set has an open neighborhood whose components
have uniformly large images. One may attach arbitrary preconnected pieces
meeting the neighborhood without changing the bound. -/
public theorem exists_largeImageNeighborhood {N E : Type*} [TopologicalSpace N]
    [LocallyConnectedSpace N] [MetricSpace E] (G : N → E)
    (hG : ∀ U : Set N, IsOpen U → U.Nonempty → (G '' U).Nontrivial)
    {K W : Set N} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ V : Set N, IsOpen V ∧ K ⊆ V ∧ V ⊆ W ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {ι : Type u} (T : ι → Set N), (∀ i, IsPreconnected (T i)) →
        (∀ i, (T i ∩ V).Nonempty) → ∀ y ∈ V ∪ ⋃ i, T i, ∀ c : E,
          ¬ connectedComponentIn (V ∪ ⋃ i, T i) y ⊆ G ⁻¹' closedBall c δ := by
  let U (x : K) := connectedComponentIn W x.val
  have hx (x : K) : x.val ∈ U x := mem_connectedComponentIn (hKW x.property)
  have ho (x : K) : IsOpen (U x) := hW.connectedComponentIn
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U ho
    (fun x h ↦ mem_iUnion.mpr ⟨⟨x, h⟩, hx ⟨x, h⟩⟩)
  let V := ⋃ x ∈ s, U x
  have hsub : V ⊆ W := iUnion₂_subset fun x _ ↦ connectedComponentIn_subset W x.val
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x ∈ (s : Set K), ∀ c : E,
      ¬ U x ⊆ G ⁻¹' closedBall c δ := by
    refine (eventually_all_finite s.finite_toSet).mpr ?_
    intro x _
    obtain ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, hne⟩ := hG (U x) (ho x) ⟨_, hx x⟩
    filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.mpr hne))] with δ hδ c h
    have hp' : dist (G p) c ≤ δ := mem_closedBall.mp (h hp)
    have hq' : dist (G q) c ≤ δ := mem_closedBall.mp (h hq)
    linarith only [hp', hq', hδ.2, dist_triangle (G p) c (G q), dist_comm c (G q)]
  obtain ⟨δ, hδ, hbound⟩ := (eventually_mem_nhdsWithin.and hsmall).exists
  refine ⟨V, isOpen_iUnion fun x ↦ isOpen_iUnion fun _ ↦ ho x, hs, hsub, δ, hδ, ?_⟩
  intro ι T hT hmeet y hy c hc
  let P := V ∪ ⋃ i, T i
  have hhit : ∃ z ∈ V, z ∈ connectedComponentIn P y := by
    rcases hy with hy | hy
    · exact ⟨y, hy, mem_connectedComponentIn (.inl hy)⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    obtain ⟨z, hzi, hz⟩ := hmeet i
    exact ⟨z, hz, (hT i).subset_connectedComponentIn hi
      ((subset_iUnion T i).trans subset_union_right) hzi⟩
  obtain ⟨z, hz, hzy⟩ := hhit
  obtain ⟨x, hxs, hzx⟩ := mem_iUnion₂.mp hz
  have hu : U x ⊆ P := fun _ hp ↦ .inl (mem_iUnion₂.mpr ⟨x, hxs, hp⟩)
  rw [connectedComponentIn_eq hzy] at hc
  exact hbound x hxs c ((isPreconnected_connectedComponentIn.subset_connectedComponentIn hzx hu).trans hc)

/-- The graph projection in each sheet chart distinguishes two image
points in every nonempty open set of the glued atlas. -/
public theorem EmbeddedShrinkerChartAtlas.immersion_image_nontrivial
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E) (U : Set A.manifold) (hU : IsOpen U) (hne : U.Nonempty) :
    (A.immersion '' U).Nontrivial := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, a, rfl⟩ := A.ιMap_surjective x
  have ho := (A.isOpen_V i).isOpenMap_subtype_val _ (hU.preimage (A.ιMap_continuous i))
  have hmem : Subtype.val '' (A.ιMap i ⁻¹' U) ∈ 𝓝[≠] a.val :=
    mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ⟨a, hx, rfl⟩)
  obtain ⟨_, ⟨b, hb, rfl⟩, hne⟩ := Filter.nonempty_of_mem (inter_mem hmem self_mem_nhdsWithin)
  refine ⟨_, ⟨A.ιMap i b, hb, rfl⟩, _, ⟨A.ιMap i a, hx, rfl⟩, ?_⟩
  intro heq
  have hp := congrArg (A.p i) heq
  rw [A.immersion_comp_ιMap, A.immersion_comp_ιMap,
    (A.chart i).2.2.2.1 b.val b.property, (A.chart i).2.2.2.1 a.val a.property] at hp
  exact hne hp

/-- Uniform control for the regular shrinker atlas before attaching
connected neighborhoods of the target disks. -/
public theorem EmbeddedShrinkerChartAtlas.exists_largeImageNeighborhood
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E) {K W : Set A.manifold}
    (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ V : Set A.manifold, IsOpen V ∧ K ⊆ V ∧ V ⊆ W ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {ι : Type u} (T : ι → Set A.manifold), (∀ i, IsPreconnected (T i)) →
        (∀ i, (T i ∩ V).Nonempty) → ∀ y ∈ V ∪ ⋃ i, T i, ∀ c : E,
          ¬ connectedComponentIn (V ∪ ⋃ i, T i) y ⊆ A.immersion ⁻¹' closedBall c δ := by
  let := ChartedSpace.locallyConnectedSpace (ℝ × ℝ) A.manifold
  exact LeanGeometry.Ilmanen1995.exists_largeImageNeighborhood
    A.immersion A.immersion_image_nontrivial hK hW hKW

end LeanGeometry.Ilmanen1995
