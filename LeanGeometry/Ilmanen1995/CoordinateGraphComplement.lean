module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Analysis.Complex.Basic

/-! # Components cut out by an open coordinate-disk cover

Each component of the complement of the disk frontiers lies in one
covering disk. In the interior of the covered region it is represented
by an open connected subset of the coordinate plane.
-/

namespace LeanGeometry.Ilmanen1995

open Set

/-- A component that meets a covering open set and avoids all the cover
frontiers lies entirely in that one open set. -/
public theorem connectedComponentIn_sdiff_frontiers_subset_cover {ι X : Type*}
    [TopologicalSpace X] (D : ι → Set X) (hD : ∀ i, IsOpen (D i))
    {U : Set X} (hcover : U ⊆ ⋃ i, D i) {x : X}
    (hx : x ∈ U \ ⋃ i, frontier (D i)) :
    ∃ i, connectedComponentIn (U \ ⋃ j, frontier (D j)) x ⊆ D i := by
  obtain ⟨i,hxi⟩ := mem_iUnion.mp (hcover hx.1)
  let C := connectedComponentIn (U \ ⋃ j, frontier (D j)) x
  have hC : C ⊆ U \ ⋃ j, frontier (D j) := connectedComponentIn_subset _ _
  refine ⟨i, isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (hD i)
    ⟨x,mem_connectedComponentIn hx,hxi⟩ ?_⟩
  intro y hy
  by_contra hn
  have hF : y ∈ frontier (D i) := by
    rw [frontier,(hD i).interior_eq]
    exact ⟨hy.1,hn⟩
  exact (hC hy.2).2 (mem_iUnion.mpr ⟨i,hF⟩)

/-- After removing finitely many material coordinate-circle frontiers
from an open covered region, each remaining component is homeomorphic
to an open connected plane region within a single coordinate disk. -/
public theorem exists_open_plane_region_for_coordinate_graph_complement {ι M : Type*}
    [Finite ι] [TopologicalSpace M] [LocallyConnectedSpace M]
    (e : ι → OpenPartialHomeomorph M ℂ) (c : ι → ℂ) (r : ι → ℝ)
    (hchart : ∀ i, Metric.ball (c i) (r i) ⊆ (e i).target)
    {U : Set M} (hU : IsOpen U)
    (hcover : U ⊆ ⋃ i, (e i).symm '' Metric.ball (c i) (r i))
    {x : M}
    (hx : x ∈ U \ ⋃ i, frontier ((e i).symm '' Metric.ball (c i) (r i))) :
    let C := connectedComponentIn (U \ ⋃ i, frontier ((e i).symm '' Metric.ball (c i) (r i))) x
    ∃ i, IsOpen C ∧ IsOpen (e i '' C) ∧ IsConnected (e i '' C) ∧
      e i '' C ⊆ Metric.ball (c i) (r i) ∧ Nonempty (C ≃ₜ (e i '' C)) := by
  intro C
  let D (i : ι) := (e i).symm '' Metric.ball (c i) (r i)
  let F := U \ ⋃ i, frontier (D i)
  have hD (i : ι) : IsOpen (D i) :=
    (e i).isOpen_image_symm_of_subset_target Metric.isOpen_ball (hchart i)
  obtain ⟨i,hi⟩ := connectedComponentIn_sdiff_frontiers_subset_cover D hD hcover hx
  have hFopen : IsOpen F := hU.sdiff (isClosed_iUnion_of_finite fun _ ↦ isClosed_frontier)
  have hCopen : IsOpen C := hFopen.connectedComponentIn
  have hsource : C ⊆ (e i).source := hi.trans (by
    rintro _ ⟨y,hy,rfl⟩
    exact (e i).map_target (hchart i hy))
  have hcts : ContinuousOn (e i) C := (e i).continuousOn.mono hsource
  have himage : e i '' C ⊆ Metric.ball (c i) (r i) := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,rfl⟩ := hi hy
    simpa only [(e i).right_inv (hchart i hz)] using hz
  have hc : IsConnected C := isConnected_connectedComponentIn_iff.mpr hx
  refine ⟨i, hCopen, (e i).isOpen_image_of_subset_source hCopen hsource, hc.image _ hcts, himage, ?_⟩
  let coord (y : C) : e i '' C := ⟨e i y.val, mem_image_of_mem _ y.property⟩
  have hinv (y : e i '' C) : (e i).symm y.val ∈ C := by
    obtain ⟨z,hz,hzy⟩ := y.property
    rw [← hzy,(e i).left_inv (hsource hz)]
    exact hz
  let inv (y : e i '' C) : C := ⟨(e i).symm y.val,hinv y⟩
  have htarg : e i '' C ⊆ (e i).target := himage.trans (hchart i)
  refine ⟨{
    toFun := coord
    invFun := inv
    left_inv := fun y ↦ Subtype.ext ((e i).left_inv (hsource y.property))
    right_inv := fun y ↦ Subtype.ext ((e i).right_inv (htarg y.property))
    continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp hcts).subtype_mk _
    continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp
      ((e i).continuousOn_symm.mono htarg)).subtype_mk _ }⟩

end LeanGeometry.Ilmanen1995
