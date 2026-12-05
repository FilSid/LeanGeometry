module

public import LeanGeometry.Ilmanen1995.PlanarComplementComponents
public import Mathlib.Topology.MetricSpace.Thickening

/-! # Disjoint neighborhoods of planar complementary components -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Metric Set Topology

/-- The frontier of a closed complementary component in the plane is
exactly the part of the physical frontier on that component. -/
public theorem frontier_planarComplementComponent_eq {P : Set ℂ}
    (hP : IsOpen P) {w : ℂ} (hw : w ∈ Pᶜ) :
    frontier (connectedComponentIn Pᶜ w) = frontier P ∩ connectedComponentIn Pᶜ w := by
  have hClosed : IsClosed (connectedComponentIn Pᶜ w) := by
    rw [connectedComponentIn_eq_image hw]
    exact hP.isClosed_compl.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  rw [frontier, hClosed.closure_eq]
  ext x
  constructor
  · rintro ⟨hx,hNot⟩
    refine ⟨⟨?_,fun hu ↦ connectedComponentIn_subset _ _ hx (interior_subset hu)⟩,hx⟩
    by_contra hCl
    have hInt : x ∈ interior Pᶜ := by rwa [interior_compl]
    obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hInt)
    have hSub := (isConnected_ball hε).isPreconnected.subset_connectedComponentIn
      (mem_ball_self hε) hBall
    exact hNot (mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (ball_mem_nhds _ hε) (hSub.trans_eq (connectedComponentIn_eq hx).symm)))
  · rintro ⟨hx,hC⟩
    refine ⟨hC,fun h ↦ ?_⟩
    have hInt := interior_mono (connectedComponentIn_subset Pᶜ w) h
    rw [interior_compl] at hInt
    exact hInt (frontier_subset_closure hx)

/-- In the complex plane the open metric thickening of any connected
set is connected. Every ball used in the thickening meets the set. -/
public theorem isConnected_thickening_complex {K : Set ℂ} (hK : IsConnected K)
    {ε : ℝ} (hε : 0 < ε) : IsConnected (thickening ε K) := by
  let V (x : K) := K ∪ ball x.val ε
  have hEq : thickening ε K = ⋃ x : K, V x := by
    refine subset_antisymm ?_ (iUnion_subset fun x ↦ union_subset
      (self_subset_thickening hε _) (ball_subset_thickening x.property _))
    rw [thickening_eq_biUnion_ball]
    exact iUnion₂_subset fun x hx ↦
      (subset_union_right (s := K)).trans (subset_iUnion V ⟨x,hx⟩)
  refine ⟨hK.nonempty.mono (self_subset_thickening hε _),?_⟩
  rw [hEq]
  apply isPreconnected_iUnion (hK.nonempty.mono (subset_iInter fun x ↦ subset_union_left))
  exact fun x ↦ hK.isPreconnected.union x.val x.property (mem_ball_self hε)
    (isConnected_ball hε).isPreconnected

/-- A finite family of closed connected sets, at most one unbounded,
admits pairwise disjoint closed metric thickenings of a common positive
radius. The matching open thickenings are connected neighborhoods. -/
public theorem exists_separated_connected_thickenings
    {ι : Type*} [Finite ι] (K : ι → Set ℂ) (hK : ∀ i, IsClosed (K i))
    (hConn : ∀ i, IsConnected (K i)) (hDis : Pairwise (Disjoint on K))
    (exterior : ι) (hComp : ∀ i, i ≠ exterior → IsCompact (K i)) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε ≤ δ →
      (∀ i, IsOpen (thickening ε (K i)) ∧ IsConnected (thickening ε (K i)) ∧
        K i ⊆ thickening ε (K i)) ∧
      Pairwise (Disjoint on fun i ↦ cthickening ε (K i)) := by
  have hPair (ij : ι × ι) : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ij.1 ≠ ij.2 →
      Disjoint (cthickening δ (K ij.1)) (cthickening δ (K ij.2)) := by
    by_cases h : ij.1 = ij.2
    · exact Eventually.of_forall fun _ hn ↦ (hn h).elim
    have hOne : ∃ δ > 0, Disjoint (cthickening δ (K ij.1)) (cthickening δ (K ij.2)) := by
      by_cases hI : ij.1 = exterior
      · obtain ⟨δ,hδ,hD⟩ := (hDis h).symm.exists_cthickenings
          (hComp ij.2 (fun hJ ↦ h (hI.trans hJ.symm))) (hK ij.1)
        exact ⟨δ,hδ,hD.symm⟩
      · exact (hDis h).exists_cthickenings (hComp ij.1 hI) (hK ij.2)
    obtain ⟨δ,hδ,hD⟩ := hOne
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with η hη _
    exact hD.mono (cthickening_mono hη.le _) (cthickening_mono hη.le _)
  have hPos : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hSep⟩ := (hPos.and (eventually_all.mpr hPair)).exists
  refine ⟨δ,hδ,fun ε hε hεδ ↦ ⟨fun i ↦ ⟨isOpen_thickening,
    isConnected_thickening_complex (hConn i) hε,self_subset_thickening hε _⟩,?_⟩⟩
  intro i j hij
  exact (hSep (i,j) hij).mono (cthickening_mono hεδ _) (cthickening_mono hεδ _)

/-- The actual finitely many components of a bounded open region's
closed planar complement have disjoint connected open neighborhoods.
Their closed thickenings remain disjoint under any smaller radius. -/
public theorem exists_planarComplementComponent_neighborhoods
    {P : Set ℂ} [Finite (ConnectedComponents ↥Pᶜ)]
    (hP : IsOpen P) (hB : Bornology.IsBounded P) :
    let K (i : ConnectedComponents ↥Pᶜ) : Set ℂ :=
      (Subtype.val : ↥Pᶜ → ℂ) '' (ConnectedComponents.mk ⁻¹' {i})
    ∃ δ > 0, ∀ ε, 0 < ε → ε ≤ δ →
      (∀ i, IsOpen (thickening ε (K i)) ∧ IsConnected (thickening ε (K i)) ∧
        K i ⊆ thickening ε (K i)) ∧
      Pairwise (Disjoint on fun i ↦ cthickening ε (K i)) ∧
      (∀ i, cthickening ε (K i) ∩ Pᶜ = K i) := by
  intro K
  have hK (z : ↥Pᶜ) : K (ConnectedComponents.mk z) = connectedComponentIn Pᶜ z.val := by
    change (Subtype.val : ↥Pᶜ → ℂ) '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk z}) = _
    rw [connectedComponents_preimage_singleton,connectedComponentIn_eq_image z.property]
  have hClosed (i : ConnectedComponents ↥Pᶜ) : IsClosed (K i) := by
    obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe i
    rw [hK,connectedComponentIn_eq_image z.property]
    exact hP.isClosed_compl.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hConn (i : ConnectedComponents ↥Pᶜ) : IsConnected (K i) := by
    obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe i
    rw [hK,isConnected_connectedComponentIn_iff]
    exact z.property
  have hDis : Pairwise (Disjoint on K) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact hij (hx.symm.trans ((congrArg ConnectedComponents.mk (Subtype.ext e)).symm.trans hy))
  obtain ⟨w,hw,_,_,_,hComp⟩ := exists_compact_holes_of_bounded_planar_domain hP hB
  let w' : ↥Pᶜ := ⟨w,hw⟩
  have hCompact (i : ConnectedComponents ↥Pᶜ) (hi : i ≠ ConnectedComponents.mk w') :
      IsCompact (K i) := by
    obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe i
    rw [hK]
    apply hComp z.val z.property
    rw [← hK w']
    rintro ⟨u,hu,he⟩
    exact hi ((congrArg ConnectedComponents.mk (Subtype.ext he)).symm.trans hu)
  obtain ⟨δ,hδ,hSep⟩ :=
    exists_separated_connected_thickenings K hClosed hConn hDis (ConnectedComponents.mk w') hCompact
  refine ⟨δ,hδ,fun ε hε hεδ ↦ ?_⟩
  obtain ⟨hN,hNeigh⟩ := hSep ε hε hεδ
  refine ⟨hN,hNeigh,fun i ↦ subset_antisymm ?_ ?_⟩
  · rintro x ⟨hi,hx⟩
    let z : ↥Pᶜ := ⟨x,hx⟩
    have hz : x ∈ K (ConnectedComponents.mk z) := ⟨z,rfl,rfl⟩
    by_contra hn
    have hne : i ≠ ConnectedComponents.mk z := fun h ↦ hn (h.symm ▸ hz)
    exact (disjoint_left.mp (hNeigh hne) hi)
      ((self_subset_cthickening (δ := ε) _) hz)
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨(self_subset_cthickening (δ := ε) _) ⟨z,hz,rfl⟩,z.property⟩

end LeanGeometry.Ilmanen1995
