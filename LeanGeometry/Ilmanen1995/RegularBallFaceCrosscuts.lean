module

public import LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

/-! # Actual material faces and their planar cuts -/

namespace LeanGeometry.Ilmanen1995

open Function Set SignType Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ

namespace RegularBallCoordinateArrangement

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}

omit [T2Space M] [FiniteDimensional ℝ E] in
private theorem sign_region_eq (D : RegularBallCoordinateArrangement S y r) (hr : 0 ≤ r) :
    {x | sign (D.score none x) < 0 ∧ ∀ i, sign (D.score i x) ≠ 0} =
      S.position ⁻¹' Metric.ball y r \ D.graph := by
  have hSign (t : ℝ) : sign t < 0 ↔ t < 0 := by
    rw [← not_le, sign_nonneg_iff, not_le]
  ext x
  change (sign (D.score none x) < 0 ∧ ∀ i, sign (D.score i x) ≠ 0) ↔
    (S.position x ∈ Metric.ball y r ∧ x ∉ D.graph)
  rw [hSign,D.boundary_score,sub_neg,Metric.mem_ball,dist_eq_norm,
    sq_lt_sq₀ (norm_nonneg _) hr]
  simp only [graph,mem_iUnion,mem_ofPred_eq,not_exists,ne_eq,sign_eq_zero_iff]

omit [T2Space M] in
/-- The material graph cuts the original open ball into finitely many
components. This derives the normal-crossing sign decomposition from
the actual circle arrangement. -/
public theorem finite_material_faces (D : RegularBallCoordinateArrangement S y r) (hr : 0 ≤ r) :
    Finite (ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph)) := by
  let W : Set (Option (Fin D.n) → SignType) := {s | s none < 0 ∧ ∀ i, s i ≠ 0}
  let K := S.position ⁻¹' Metric.closedBall y r
  have hK : IsCompact K := S.proper.isCompact_preimage (isCompact_closedBall _ _)
  have hA : {x | (fun i ↦ sign (D.score i x)) ∈ W} = S.position ⁻¹' Metric.ball y r \ D.graph :=
    D.sign_region_eq hr
  rw [← hA]
  exact finite_connectedComponents_of_material_sign_region S.charts S.cover S.inverse S.inverse_eq
    D.score D.smooth_score K hK W (by rw [hA]; exact sdiff_subset.trans (preimage_mono Metric.ball_subset_closedBall))
    (fun j x _ ↦ D.regular j x) (fun j x _ ↦ D.crossing j x) (fun x _ ↦ D.no_triple x)

/-- The actual frontier of each face has a finite preconnected cover.
The proof obtains every local piece from the transverse material scores. -/
public theorem exists_finite_frontier_pieces (D : RegularBallCoordinateArrangement S y r)
    (hr : 0 ≤ r) (x : M) :
    let C := connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) x
    ∃ (n : ℕ) (P : Fin n → Set M), (∀ i, IsPreconnected (P i) ∧ P i ⊆ frontier C) ∧
      frontier C = ⋃ i, P i := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  let W : Set (Option (Fin D.n) → SignType) := {s | s none < 0 ∧ ∀ i, s i ≠ 0}
  let K := S.position ⁻¹' Metric.closedBall y r
  have hK : IsCompact K := S.proper.isCompact_preimage (isCompact_closedBall _ _)
  have hA : {x | (fun i ↦ sign (D.score i x)) ∈ W} = S.position ⁻¹' Metric.ball y r \ D.graph :=
    D.sign_region_eq hr
  have hOpen : IsOpen {x | (fun i ↦ sign (D.score i x)) ∈ W} := by
    rw [hA]
    exact (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  simpa only [hA] using
    exists_finite_frontier_pieces_of_material_sign_component S.charts S.cover S.inverse S.inverse_eq
      D.score D.smooth_score K hK W hOpen
      (by rw [hA]; exact sdiff_subset.trans (preimage_mono Metric.ball_subset_closedBall))
      (fun j x _ ↦ D.regular j x) (fun j x _ ↦ D.crossing j x) (fun x _ ↦ D.no_triple x) x

/-- In each actual complementary component, construct a finite chain of
proper embedded material arcs which merge all plane complementary
components in one coordinate chart. Each open arc stays in its original
face and avoids the original graph and the fixed cutting level. -/
public theorem exists_material_face_crosscuts (D : RegularBallCoordinateArrangement S y r)
    (hr : 0 ≤ r) {x : M} (hx : x ∈ S.position ⁻¹' Metric.ball y r \ D.graph) :
    let C := connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) x
    let e (i : Fin D.n) := materialComplexChart (S.charts (D.chartIndex i))
    ∃ (i : Fin D.n) (cuts : List (ℂ × ℂ)),
      let P := e i '' C
      cuts.length = Nat.card (ConnectedComponents ↥Pᶜ) - 1 ∧
      ProperPlanarCrosscutChain P cuts ∧ IsConnected (planarCrosscutDomain P cuts)ᶜ ∧
      (∀ before after, cuts = before ++ after →
        Finite (ConnectedComponents ↥(planarCrosscutDomain P before)ᶜ) ∧
          Nat.card (ConnectedComponents ↥(planarCrosscutDomain P before)ᶜ) + before.length =
            Nat.card (ConnectedComponents ↥Pᶜ)) ∧
      ∀ before after p q, cuts = before ++ (p,q) :: after →
        (e i).symm '' openSegment ℝ p q ⊆ C ∧
        Disjoint ((e i).symm '' openSegment ℝ p q) D.graph ∧
        IsClosedEmbedding (fun t : Icc (0 : ℝ) 1 ↦ (e i).symm (AffineMap.lineMap p q t.val)) ∧
        IsProperMap (fun t : Icc (0 : ℝ) 1 ↦ (e i).symm (AffineMap.lineMap p q t.val)) := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  intro C e
  obtain ⟨n,P,hP,hFull⟩ := D.exists_finite_frontier_pieces hr x
  exact exists_coordinate_face_crosscut_chain e D.center D.radius D.target
    (Metric.isOpen_ball.preimage S.proper.continuous) D.isClosed_graph
    ((preimage_mono Metric.ball_subset_closedBall).trans D.cover)
    D.frontier_disk_subset_graph hx P (fun j ↦ (hP j).1) (fun j ↦ (hP j).2) hFull.subset

end RegularBallCoordinateArrangement

namespace ProperImmersedSurfaceSlice

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- From the regularity of a fixed material ball cut, construct an actual
finite disk arrangement and a hole-merging cut chain for every face.
The chosen arcs are proper embedded material paths. The open cut face
remains connected and its complementary components merge one at a time. -/
public theorem exists_coordinateArrangement_and_faceCrosscuts_of_regular_ball
    (S : ProperImmersedSurfaceSlice M E) (y : E) {r : ℝ} (hr : 0 ≤ r)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x - y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (S.charts j x) ≠ 0) :
    ∃ D : RegularBallCoordinateArrangement S y r,
      let U := S.position ⁻¹' Metric.ball y r \ D.graph
      let e (i : Fin D.n) := materialComplexChart (S.charts (D.chartIndex i))
      Finite (ConnectedComponents ↥U) ∧
      ∀ x ∈ U,
        let C := connectedComponentIn U x
        ∃ (i : Fin D.n) (cuts : List (ℂ × ℂ)),
          let P := e i '' C
          cuts.length = Nat.card (ConnectedComponents ↥Pᶜ) - 1 ∧
          ProperPlanarCrosscutChain P cuts ∧ IsConnected (planarCrosscutDomain P cuts) ∧
          IsConnected (planarCrosscutDomain P cuts)ᶜ ∧
          (∀ before after, cuts = before ++ after →
            Finite (ConnectedComponents ↥(planarCrosscutDomain P before)ᶜ) ∧
              Nat.card (ConnectedComponents ↥(planarCrosscutDomain P before)ᶜ) + before.length =
                Nat.card (ConnectedComponents ↥Pᶜ)) ∧
          ∀ before after p q, cuts = before ++ (p,q) :: after →
            (e i).symm '' openSegment ℝ p q ⊆ C ∧
            Disjoint ((e i).symm '' openSegment ℝ p q) D.graph ∧
            IsClosedEmbedding (fun t : Icc (0 : ℝ) 1 ↦ (e i).symm (AffineMap.lineMap p q t.val)) ∧
            IsProperMap (fun t : Icc (0 : ℝ) 1 ↦ (e i).symm (AffineMap.lineMap p q t.val)) := by
  obtain ⟨D⟩ := S.exists_coordinateArrangement_of_regular_ball y r hReg
  refine ⟨D,D.finite_material_faces hr,?_⟩
  intro x hx
  obtain ⟨i,cuts,hN,hChain,hComp,hCount,hArcs⟩ := D.exists_material_face_crosscuts hr hx
  let U := S.position ⁻¹' Metric.ball y r \ D.graph
  let C := connectedComponentIn U x
  let e := materialComplexChart (S.charts (D.chartIndex i))
  have hFinal : ProperPlanarCrosscutChain (e '' C) (cuts ++ []) := by
    simpa only [List.append_nil] using hChain
  exact ⟨i,cuts,hN,hChain,hFinal.connected_at_prefix,hComp,hCount,hArcs⟩

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
