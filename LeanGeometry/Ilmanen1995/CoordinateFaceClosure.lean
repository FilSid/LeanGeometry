module

public import LeanGeometry.Ilmanen1995.CoordinateGraphComplement

/-! # Compact chart closures of complementary material faces -/

namespace LeanGeometry.Ilmanen1995

open Set Topology

/-- A face of a closed graph containing the frontiers of a coordinate-disk
cover has compact closure within one chart, provided the chosen disks have
closed disks contained in their chart targets. Its planar closure and
frontier are the images of the actual material closure and frontier. -/
public theorem exists_coordinate_chart_of_closed_graph_face {ι M : Type*}
    [TopologicalSpace M] [T2Space M] [LocallyConnectedSpace M]
    (e : ι → OpenPartialHomeomorph M ℂ) (c : ι → ℂ) (r : ι → ℝ)
    (hchart : ∀ i, Metric.closedBall (c i) (r i) ⊆ (e i).target)
    {U G : Set M} (hU : IsOpen U) (hG : IsClosed G)
    (hCover : U ⊆ ⋃ i, (e i).symm '' Metric.ball (c i) (r i))
    (hFront : ∀ i, frontier ((e i).symm '' Metric.ball (c i) (r i)) ⊆ G)
    {x : M} (hx : x ∈ U \ G) :
    let C := connectedComponentIn (U \ G) x
    ∃ i, IsOpen C ∧ IsConnected C ∧ IsCompact (closure C) ∧
      closure C ⊆ (e i).symm '' Metric.closedBall (c i) (r i) ∧
      e i '' C ⊆ Metric.ball (c i) (r i) ∧
      e i '' closure C = closure (e i '' C) ∧
      e i '' frontier C = frontier (e i '' C) ∧
      Nonempty (closure C ≃ₜ closure (e i '' C)) := by
  intro C
  let D (i : ι) := (e i).symm '' Metric.ball (c i) (r i)
  have hD (i : ι) : IsOpen (D i) := (e i).isOpen_image_symm_of_subset_target Metric.isOpen_ball
    (Metric.ball_subset_closedBall.trans (hchart i))
  have hx' : x ∈ U \ ⋃ i, frontier (D i) :=
    ⟨hx.1, fun h ↦ hx.2 ((iUnion_subset hFront) h)⟩
  obtain ⟨i, hi⟩ := connectedComponentIn_sdiff_frontiers_subset_cover D hD hCover hx'
  have hsub : U \ G ⊆ U \ ⋃ i, frontier (D i) := by
    intro y hy
    exact ⟨hy.1, fun hz ↦ hy.2 ((iUnion_subset hFront) hz)⟩
  have hCD : C ⊆ D i := (connectedComponentIn_mono x hsub).trans hi
  let K := (e i).symm '' Metric.closedBall (c i) (r i)
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    ((e i).continuousOn_symm.mono (hchart i))
  have hCK : closure C ⊆ K :=
    closure_minimal (hCD.trans (image_mono Metric.ball_subset_closedBall)) hK.isClosed
  have hCS : closure C ⊆ (e i).source := hCK.trans (by
    rintro _ ⟨z,hz,rfl⟩
    exact (e i).map_target (hchart i hz))
  have hC : IsCompact (closure C) := hK.of_isClosed_subset isClosed_closure hCK
  have hCo : IsOpen C := (hU.sdiff hG).connectedComponentIn
  have hCconn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hx
  have hCTS : C ⊆ (e i).source := subset_closure.trans hCS
  have hEC : e i '' C ⊆ Metric.ball (c i) (r i) := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,rfl⟩ := hCD hz
    rw [(e i).right_inv ((hchart i) (Metric.ball_subset_closedBall hw))]
    exact hw
  have hImg : e i '' closure C = closure (e i '' C) := by
    refine subset_antisymm ?_ (closure_minimal (image_mono subset_closure)
      ((hC.image_of_continuousOn ((e i).continuousOn.mono hCS)).isClosed))
    rintro _ ⟨z,hz,rfl⟩
    exact mem_closure_image ((e i).continuousOn.continuousAt
      ((e i).open_source.mem_nhds (hCS hz))) hz
  have hFrontier : e i '' frontier C = frontier (e i '' C) := by
    rw [hCo.frontier_eq, ((e i).isOpen_image_of_subset_source hCo hCTS).frontier_eq, ← hImg]
    ext z
    constructor
    · rintro ⟨w,⟨hw,hwC⟩,rfl⟩
      refine ⟨mem_image_of_mem _ hw,?_⟩
      rintro ⟨y,hy,heq⟩
      exact hwC ((e i).injOn (hCTS hy) (hCS hw) heq ▸ hy)
    · rintro ⟨⟨w,hw,rfl⟩,hWC⟩
      exact ⟨w,⟨hw,fun hwC ↦ hWC (mem_image_of_mem _ hwC)⟩,rfl⟩
  refine ⟨i,hCo,hCconn,hC,hCK,hEC,hImg,hFrontier,?_⟩
  let f (z : closure C) : e i '' closure C := ⟨e i z.val,mem_image_of_mem _ z.property⟩
  have hInv (z : e i '' closure C) : (e i).symm z.val ∈ closure C := by
    obtain ⟨y,hy,heq⟩ := z.property
    rw [← heq,(e i).left_inv (hCS hy)]
    exact hy
  have hTarget : e i '' closure C ⊆ (e i).target := by
    rintro _ ⟨z,hz,rfl⟩
    exact (e i).map_source (hCS hz)
  rw [← hImg]
  exact ⟨{
    toFun := f
    invFun := fun z ↦ ⟨(e i).symm z.val,hInv z⟩
    left_inv := fun z ↦ Subtype.ext ((e i).left_inv (hCS z.property))
    right_inv := fun z ↦ Subtype.ext ((e i).right_inv (hTarget z.property))
    continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp ((e i).continuousOn.mono hCS)).subtype_mk _
    continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp
      ((e i).continuousOn_symm.mono hTarget)).subtype_mk _ }⟩

end LeanGeometry.Ilmanen1995
