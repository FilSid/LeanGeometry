module

public import LeanGeometry.Ilmanen1995.RegularBallOuterShoreEquiv

/-! # The material sphere and ball membership of the retained physical edges -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open Function Set Topology

local notation "Plane" => ℝ × ℝ
local notation "I°" => Ioo (0 : ℝ) 1

variable {M E ι : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

variable {G : ι → Set M} (owner : ι → Option (Fin D.n))
  (hOwner : ∀ i, G i ⊆ {x | D.score (owner i) x = 0})
  (hScoreCover : ∀ l, {x | D.score l x = 0} ⊆ ⋃ i : {i // owner i = l}, G i.val)
  {γ : ι → ℝ → M} {a b : ι → ℝ} {n : ι → ℕ}
  {p : ∀ i, Fin (n i+1) → ℝ} (graph : MaterialPeriodicSubdivision γ a b G n p)
  (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
  {V : Set M} {m : (Σ i : ι, Fin (n i)) ⊕ F.Cut → ℕ}
  {q : ∀ i : (Σ j : ι, Fin (n j)) ⊕ F.Cut, Fin (m i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim (periodicGraphEdgePath γ p) F.path) V m q)

local notation "O" => Σ i, Fin (n i)
local notation "α" => periodicGraphEdgePath γ p
local notation "Γ" => Sum.elim α F.path

local notation "FinEdge" => (Σ i : (Σ j : ι, Fin (n j)) ⊕ F.Cut, Fin (m i))

include hOwner hScoreCover graph data in
/-- At every open parameter, membership in the true radial sphere or
open ball agrees with the classifier used by the selected outer shore
table. The score of an auxiliary divider cannot change sign on its
connected open arc. -/
public theorem outerShoreClassifiers_iff_position (hr : 0 ≤ r) (e : FinEdge) (t : I°) :
    let x := periodicGraphEdgePath Γ q e t.val
    (D.isOuterSphereEdge owner F e ↔ x ∈ S.position ⁻¹' Metric.sphere y r) ∧
    (D.isOuterInteriorEdge owner (γ := γ) (p := p) F (q := q) e ↔
      x ∈ S.position ⁻¹' Metric.ball y r) := by
  intro x
  have hLevel (z : M) : D.score none z = 0 ↔ z ∈ S.position ⁻¹' Metric.sphere y r := by
    change D.score none z = 0 ↔ S.position z ∈ Metric.sphere y r
    rw [D.boundary_score,sub_eq_zero,Metric.mem_sphere,dist_eq_norm,sq_eq_sq₀ (norm_nonneg _) hr]
  have hOpen (u : I°) : periodicGraphEdgePath Γ q e u.val ∈ periodicGraphOpenEdge Γ q e :=
    data.interior e ▸ mem_image_of_mem _ u.property
  rcases e with ⟨arc,j⟩
  cases arc with
  | inr c =>
    have hx : x ∈ periodicGraphOpenEdge Γ q ⟨Sum.inr c,j⟩ := hOpen t
    obtain ⟨s,hs,hsx⟩ := hx
    have hs₁ := data.node_mem_unitInterval (Sum.inr c) j.castSucc
    have hs₂ := data.node_mem_unitInterval (Sum.inr c) j.succ
    have hIn := F.open_path_subset_face c
      (show x ∈ F.path c '' I° from ⟨s,⟨hs₁.1.trans_lt hs.1,hs.2.trans_le hs₂.2⟩,hsx⟩)
    have hU := connectedComponentIn_subset _ _ hIn
    have hBall : x ∈ S.position ⁻¹' Metric.ball y r := hU.1
    have hNeg := (D.mem_openBall_iff_boundary_score_neg hr x).mp hBall
    exact ⟨⟨False.elim,fun h ↦ hNeg.ne ((hLevel x).mpr h)⟩,⟨fun _ ↦ hBall,fun _ ↦ trivial⟩⟩
  | inl d =>
    let path (u : I°) := periodicGraphEdgePath Γ q ⟨Sum.inl d,j⟩ u.val
    have hActive (u : I°) := D.active_score_on_indexed_common_refined_original_edge
      owner hOwner hScoreCover graph F data d j (hOpen u)
    by_cases hs : owner d.1 = none
    · have hz : D.score none x = 0 := hs ▸ (hActive t).1
      refine ⟨⟨fun _ ↦ (hLevel x).mp hz,fun _ ↦ hs⟩,⟨fun h ↦ (h.1 hs).elim,?_⟩⟩
      intro hb
      exact (((D.mem_openBall_iff_boundary_score_neg hr x).mp hb).ne hz).elim
    · have hNot (u : I°) : D.score none (path u) ≠ 0 :=
        (hActive u).2 none (Ne.symm hs)
      refine ⟨⟨fun h ↦ (hs h).elim,fun h ↦ (hNot t ((hLevel x).mpr h)).elim⟩,?_⟩
      let f (u : I°) := D.score none (path u)
      have hC : Continuous f := by
        let into (u : I°) : unitInterval := ⟨u.val,Ioo_subset_Icc_self u.property⟩
        exact (D.continuous_score none).comp ((data.embed ⟨Sum.inl d,j⟩).continuous.comp
          (continuous_subtype_val.subtype_mk (fun u : I° ↦ (into u).property)))
      let Z := f ⁻¹' Iio (0 : ℝ)
      have hCl : IsClosed Z := by
        have he : Z = f ⁻¹' Iic (0 : ℝ) := Set.ext fun u ↦
          ⟨fun h ↦ le_of_lt h,fun h ↦ lt_of_le_of_ne h (hNot u)⟩
        rw [he]
        exact isClosed_Iic.preimage hC
      have hClopen : IsClopen Z := ⟨hCl,isOpen_Iio.preimage hC⟩
      let : ConnectedSpace ↥I° := Subtype.connectedSpace
        (isConnected_Ioo (show (0 : ℝ) < 1 from zero_lt_one))
      let t₀ : I° := ⟨1/2,by norm_num,by norm_num⟩
      have hAll {u : I°} (h : f u < 0) (v : I°) : v ∈ Z := by
        rw [hClopen.eq_univ ⟨u,h⟩]
        exact mem_univ _
      have ht : f t₀ < 0 ↔ f t < 0 := ⟨fun h ↦ hAll h t,fun h ↦ hAll h t₀⟩
      exact ⟨fun h ↦ (D.mem_openBall_iff_boundary_score_neg hr x).mpr (ht.mp h.2),
        fun hb ↦ ⟨hs,ht.mpr ((D.mem_openBall_iff_boundary_score_neg hr x).mp hb)⟩⟩


include hOwner hScoreCover graph data in
/-- The closed carriers of all one-sided edges cover exactly the actual
material sphere, including every subdivision vertex on that sphere. -/
public theorem iUnion_outerSphereEdges_eq_materialSphere (hr : 0 ≤ r) :
    (⋃ e : {e : FinEdge // D.isOuterSphereEdge owner F e}, periodicGraphClosedEdge Γ q e.val) =
      S.position ⁻¹' Metric.sphere y r := by
  have hLevel (z : M) : D.score none z = 0 ↔ z ∈ S.position ⁻¹' Metric.sphere y r := by
    change D.score none z = 0 ↔ S.position z ∈ Metric.sphere y r
    rw [D.boundary_score,sub_eq_zero,Metric.mem_sphere,dist_eq_norm,sq_eq_sq₀ (norm_nonneg _) hr]
  ext x
  constructor
  · intro hx
    obtain ⟨⟨⟨a,j⟩,he⟩,hx⟩ := mem_iUnion.mp hx
    cases a with
    | inr c => exact he.elim
    | inl e =>
      have hOwn : owner e.1 = none := he
      have hxI : x ∈ α e '' Icc (0 : ℝ) 1 :=
        (data.cover (Sum.inl e)).symm ▸ mem_iUnion.mpr ⟨j,hx⟩
      obtain ⟨t,ht,rfl⟩ := hxI
      obtain ⟨H,_,hRead,_⟩ := graph.exists_edge_unitInterval_homeomorphs e
      have hNew : α e t ∈ periodicGraphClosedEdge γ p e :=
        hRead ⟨t,ht⟩ ▸ (H ⟨t,ht⟩).property
      have hG : α e t ∈ G e.1 :=
        (graph.cover e.1).symm ▸ mem_iUnion.mpr ⟨e.2,hNew⟩
      exact (hLevel _).mp (hOwn ▸ hOwner e.1 hG)
  · intro hx
    obtain ⟨⟨i,hi⟩,hxI⟩ := mem_iUnion.mp (hScoreCover none ((hLevel x).mpr hx))
    obtain ⟨j,hj⟩ := mem_iUnion.mp (graph.cover i ▸ hxI)
    let e : (Σ j : ι, Fin (n j)) := ⟨i,j⟩
    obtain ⟨H,_,hRead,_⟩ := graph.exists_edge_unitInterval_homeomorphs e
    obtain ⟨t,ht⟩ := H.surjective ⟨x,hj⟩
    have hxOld : x ∈ Γ (Sum.inl e) '' Icc (0 : ℝ) 1 :=
      ⟨t.val,t.property,(hRead t).symm.trans (congrArg Subtype.val ht)⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp (data.cover (Sum.inl e) ▸ hxOld)
    exact mem_iUnion.mpr ⟨⟨⟨Sum.inl e,k⟩,hi⟩,hk⟩

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
