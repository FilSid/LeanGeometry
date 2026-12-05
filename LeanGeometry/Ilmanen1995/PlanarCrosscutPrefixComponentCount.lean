module

public import LeanGeometry.Ilmanen1995.PlanarCrosscutComponentQuotient
public import LeanGeometry.Ilmanen1995.CutOpenBoundaryComplement

/-! # Complement counts along the chosen material cuts -/

namespace LeanGeometry.Ilmanen1995

open Set Topology

private theorem isClosed_complex_segment (a b : ℂ) : IsClosed (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed

/-- All intermediate chart domains are open. -/
public theorem isOpen_planarCrosscutDomain {P : Set ℂ} (hP : IsOpen P)
    (cuts : List (ℂ × ℂ)) : IsOpen (planarCrosscutDomain P cuts) := by
  induction cuts generalizing P with
  | nil => exact hP
  | cons e cuts ih =>
    exact ih (hP.sdiff (isClosed_complex_segment e.1 e.2))

/-- In an already chosen proper cut sequence, each prefix has exactly
one fewer complementary component for each cut performed. -/
public theorem ProperPlanarCrosscutChain.complement_components_at_prefix {P : Set ℂ}
    {before after : List (ℂ × ℂ)} (chain : ProperPlanarCrosscutChain P (before ++ after))
    (hP : IsOpen P) [hInitial : Finite (ConnectedComponents ↥Pᶜ)] :
    Finite (ConnectedComponents ↥(planarCrosscutDomain P before)ᶜ) ∧
      Nat.card (ConnectedComponents ↥(planarCrosscutDomain P before)ᶜ) + before.length =
        Nat.card (ConnectedComponents ↥Pᶜ) := by
  induction before generalizing P with
  | nil =>
    simp only [planarCrosscutDomain, List.length_nil, Nat.add_zero]
    exact ⟨hInitial,rfl⟩
  | cons e before ih =>
    rcases e with ⟨p,q⟩
    cases chain with
    | cons _ cut tail =>
      obtain ⟨hFin,hFirst⟩ := cut.complement_components_count hP
      let := hFin
      obtain ⟨hFin',hRest⟩ := ih tail (hP.sdiff (isClosed_complex_segment p q))
      refine ⟨hFin',?_⟩
      change Nat.card (ConnectedComponents ↥(planarCrosscutDomain (P \ segment ℝ p q) before)ᶜ) +
        (before.length + 1) = Nat.card (ConnectedComponents ↥Pᶜ)
      omega

/-- In each chosen chart of the material arrangement, an initial finite
frontier cover determines the actual complementary component count at
every cardinal prefix, including the terminal one with one component. -/
public theorem MaterialFaceSlitFamily.complement_components_of_frontier_cover
    {M : Type*} [TopologicalSpace M] [T2Space M] [LocallyConnectedSpace M]
    {U : Set M} (F : MaterialFaceSlitFamily U) (hU : IsOpen U)
    (f : ConnectedComponents ↥U) {ι : Type*} [Finite ι]
    (S : ι → Set M) (hS : ∀ i, IsPreconnected (S i)) :
    let C := connectedComponentIn U (F.representative f).val
    let P := F.chart f '' C
    IsCompact (closure C) → (∀ i, S i ⊆ frontier C) → (frontier C ⊆ ⋃ i, S i) →
    Finite (ConnectedComponents ↥Pᶜ) ∧
      ∀ k ≤ (F.cuts f).length,
        Finite (ConnectedComponents ↥(planarCrosscutDomain P ((F.cuts f).take k))ᶜ) ∧
          Nat.card (ConnectedComponents ↥(planarCrosscutDomain P ((F.cuts f).take k))ᶜ) + k =
            (F.cuts f).length + 1 := by
  intro C P hC hSsub hCover
  let e := F.chart f
  have hCo : IsOpen C := hU.connectedComponentIn
  have hCs : C ⊆ e.source := subset_closure.trans (F.closure_source f)
  have hPo : IsOpen P := e.isOpen_image_of_subset_source hCo hCs
  have hPn : P.Nonempty := (isConnected_connectedComponentIn_iff.mpr (F.representative f).property).nonempty.image e
  have hFront : e '' frontier C = frontier P :=
    chart_image_frontier_of_compact_closure e hCo (F.closure_source f) hC
  let Q (i : ι) := e '' S i
  have hQpre (i : ι) : IsPreconnected (Q i) :=
    (hS i).image _ (e.continuousOn.mono ((hSsub i).trans (frontier_subset_closure.trans (F.closure_source f))))
  have hQsub (i : ι) : Q i ⊆ Pᶜ := by
    intro z hz
    have hzF : z ∈ frontier P := hFront ▸ image_mono (hSsub i) hz
    exact (hPo.frontier_eq ▸ hzF).2
  have hQcover : frontier P ⊆ ⋃ i, Q i := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := show z ∈ e '' frontier C from hFront.symm ▸ hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hCover hw)
    exact mem_iUnion.mpr ⟨i,mem_image_of_mem e hi⟩
  let hFinP := finite_planar_complement_components_of_frontier_cover hPo hPn Q hQpre hQsub hQcover
  have hChain : ProperPlanarCrosscutChain P (F.cuts f ++ []) := by simpa only [List.append_nil] using F.chain f
  obtain ⟨_,hFull⟩ := hChain.complement_components_at_prefix hPo
  let : ConnectedSpace ↥(planarCrosscutDomain P (F.cuts f))ᶜ :=
    isConnected_iff_connectedSpace.mp (F.final_complement f)
  have hOne : Nat.card (ConnectedComponents ↥(planarCrosscutDomain P (F.cuts f))ᶜ) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩
  refine ⟨hFinP,?_⟩
  intro k hk
  have hPrefix : ProperPlanarCrosscutChain P ((F.cuts f).take k ++ (F.cuts f).drop k) :=
    (List.take_append_drop k (F.cuts f)).symm ▸ F.chain f
  obtain ⟨hFin,hCount⟩ := hPrefix.complement_components_at_prefix hPo
  refine ⟨hFin,?_⟩
  rw [List.length_take, min_eq_left hk] at hCount
  omega

/-- The actual face of the regular material ball construction supplies
the finite frontier cover and compactness. Thus the same chosen cut
chain has precisely the indicated count at every prefix. -/
public theorem RegularBallCoordinateArrangement.complement_components_at_cut_prefix
    {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ × ℝ) M]
    [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
    (D : RegularBallCoordinateArrangement S y r) (hr : 0 ≤ r) :
    let U := S.position ⁻¹' Metric.ball y r \ D.graph
    ∀ (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U),
      let C := connectedComponentIn U (F.representative f).val
      let P := F.chart f '' C
      Finite (ConnectedComponents ↥Pᶜ) ∧
        ∀ k ≤ (F.cuts f).length,
          Finite (ConnectedComponents ↥(planarCrosscutDomain P ((F.cuts f).take k))ᶜ) ∧
            Nat.card (ConnectedComponents ↥(planarCrosscutDomain P ((F.cuts f).take k))ᶜ) + k =
              (F.cuts f).length + 1 := by
  intro U F f C P
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (ℝ × ℝ) M
  have hU : IsOpen U := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  have hK : IsCompact (S.position ⁻¹' Metric.closedBall y r) :=
    S.proper.isCompact_preimage (isCompact_closedBall _ _)
  have hClosed : IsClosed (S.position ⁻¹' Metric.closedBall y r) :=
    Metric.isClosed_closedBall.preimage S.proper.continuous
  have hSub : C ⊆ S.position ⁻¹' Metric.closedBall y r :=
    (connectedComponentIn_subset _ _).trans (sdiff_subset.trans (preimage_mono Metric.ball_subset_closedBall))
  have hC := hK.of_isClosed_subset isClosed_closure (hClosed.closure_subset_iff.mpr hSub)
  obtain ⟨n,Q,hQ,hCover⟩ := D.exists_finite_frontier_pieces hr (F.representative f).val
  exact F.complement_components_of_frontier_cover hU f Q (fun i ↦ (hQ i).1) hC
    (fun i ↦ (hQ i).2) hCover.le

end LeanGeometry.Ilmanen1995
