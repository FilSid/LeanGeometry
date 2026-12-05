module

public import LeanGeometry.Ilmanen1995.PlanarComplementComponents
public import LeanGeometry.Ilmanen1995.CoordinateFaceClosure

/-! # Proper cut chains in the actual coordinate chart of a material face -/

namespace LeanGeometry.Ilmanen1995

open Set Topology

/-- Given a finite connected-piece cover of the actual frontier, choose
the chart of the face from the coordinate disk cover and construct its
finite crosscut sequence there. The open material arcs stay in the
original face, and their closed parametrizations are proper embeddings
in the material surface. -/
public theorem exists_coordinate_face_crosscut_chain {ι κ M : Type*} [Finite κ]
    [TopologicalSpace M] [T2Space M] [LocallyConnectedSpace M]
    (e : ι → OpenPartialHomeomorph M ℂ) (c : ι → ℂ) (r : ι → ℝ)
    (hChart : ∀ i, Metric.closedBall (c i) (r i) ⊆ (e i).target)
    {U G : Set M} (hU : IsOpen U) (hG : IsClosed G)
    (hCover : U ⊆ ⋃ i, (e i).symm '' Metric.ball (c i) (r i))
    (hGraph : ∀ i, frontier ((e i).symm '' Metric.ball (c i) (r i)) ⊆ G)
    {x : M} (hx : x ∈ U \ G)
    (P : κ → Set M) (hPre : ∀ j, IsPreconnected (P j))
    (hPiece : ∀ j, P j ⊆ frontier (connectedComponentIn (U \ G) x))
    (hFront : frontier (connectedComponentIn (U \ G) x) ⊆ ⋃ j, P j) :
    let C := connectedComponentIn (U \ G) x
    ∃ (i : ι) (cuts : List (ℂ × ℂ)),
      let D := e i '' C
      cuts.length = Nat.card (ConnectedComponents ↥Dᶜ) - 1 ∧
      ProperPlanarCrosscutChain D cuts ∧ IsConnected (planarCrosscutDomain D cuts)ᶜ ∧
      (∀ before after, cuts = before ++ after →
        Finite (ConnectedComponents ↥(planarCrosscutDomain D before)ᶜ) ∧
          Nat.card (ConnectedComponents ↥(planarCrosscutDomain D before)ᶜ) + before.length =
            Nat.card (ConnectedComponents ↥Dᶜ)) ∧
      ∀ before after p q, cuts = before ++ (p,q) :: after →
        (e i).symm '' openSegment ℝ p q ⊆ C ∧
        Disjoint ((e i).symm '' openSegment ℝ p q) G ∧
        IsClosedEmbedding (fun t : Icc (0 : ℝ) 1 ↦ (e i).symm (AffineMap.lineMap p q t.val)) ∧
        IsProperMap (fun t : Icc (0 : ℝ) 1 ↦ (e i).symm (AffineMap.lineMap p q t.val)) := by
  intro C
  obtain ⟨i,hCo,hCc,_,hCChart,hDball,hClosure,hFrontEq,_⟩ :=
    exists_coordinate_chart_of_closed_graph_face e c r hChart hU hG hCover hGraph hx
  let D := e i '' C
  have hClosureSrc : closure C ⊆ (e i).source := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := hCChart hy
    exact (e i).map_target (hChart i hz)
  have hCSrc : C ⊆ (e i).source := subset_closure.trans hClosureSrc
  have hDo : IsOpen D := (e i).isOpen_image_of_subset_source hCo hCSrc
  have hDc : IsConnected D := hCc.image _ ((e i).continuousOn.mono hCSrc)
  have hDb : Bornology.IsBounded D := Metric.isBounded_ball.subset hDball
  let Q (j : κ) := e i '' P j
  have hQpre (j : κ) : IsPreconnected (Q j) :=
    (hPre j).image _ ((e i).continuousOn.mono ((hPiece j).trans (frontier_subset_closure.trans hClosureSrc)))
  have hQsub (j : κ) : Q j ⊆ Dᶜ := by
    intro z hz
    have hzF : z ∈ frontier D := hFrontEq ▸ image_mono (hPiece j) hz
    rw [hDo.frontier_eq] at hzF
    exact hzF.2
  have hQfront : frontier D ⊆ ⋃ j, Q j := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := show z ∈ e i '' frontier C from hFrontEq.symm ▸ hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hFront hw)
    exact mem_iUnion.mpr ⟨j,mem_image_of_mem _ hj⟩
  obtain ⟨cuts,hLen,hChain,hFinal,hCounts⟩ := exists_planarCrosscutChain_of_finite_frontier_cover
    hDo hDc hDb Q hQpre hQsub hQfront
  refine ⟨i,cuts,hLen,hChain,hFinal,hCounts,?_⟩
  intro before after p q hEq
  obtain hCut : ProperPlanarCrosscut (planarCrosscutDomain D before) p q := by
    rw [hEq] at hChain
    exact hChain.at_step
  have hSub : openSegment ℝ p q ⊆ D :=
    hCut.inside.trans (planarCrosscutDomain_subset_avoiding D before).1
  have hMatArc : (e i).symm '' openSegment ℝ p q ⊆ C := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,rfl⟩ := hSub hz
    rwa [(e i).left_inv (hCSrc hw)]
  have hSegIn : segment ℝ p q ⊆ (e i).target := by
    rw [← closure_openSegment]
    have hSegClosure := closure_mono hSub
    rw [← hClosure] at hSegClosure
    intro z hz
    obtain ⟨w,hw,rfl⟩ := hSegClosure hz
    exact (e i).map_source (hClosureSrc hw)
  have hParam (t : Icc (0 : ℝ) 1) : AffineMap.lineMap p q t.val ∈ (e i).target :=
    hSegIn (segment_eq_image_lineMap ℝ p q ▸ mem_image_of_mem _ t.property)
  have hEmb : IsClosedEmbedding (fun t : Icc (0 : ℝ) 1 ↦ (e i).symm (AffineMap.lineMap p q t.val)) := by
    let : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hC : Continuous (fun t : Icc (0 : ℝ) 1 ↦ (e i).symm (AffineMap.lineMap p q t.val)) := by
      apply continuousOn_univ.mp
      exact (e i).continuousOn_symm.comp (AffineMap.lineMap_continuous.comp continuous_subtype_val).continuousOn
        (fun t _ ↦ hParam t)
    refine hC.isClosedEmbedding (fun s t hst ↦ ?_)
    exact Subtype.ext (AffineMap.lineMap_injective ℝ hCut.distinct
      ((e i).symm.injOn (hParam s) (hParam t) hst))
  exact ⟨hMatArc,disjoint_left.mpr (fun y hy hG' ↦
    (connectedComponentIn_subset _ _ (hMatArc hy)).2 hG'), hEmb,hEmb.isProperMap⟩

end LeanGeometry.Ilmanen1995
