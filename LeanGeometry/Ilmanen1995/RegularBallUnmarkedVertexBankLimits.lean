module

public import LeanGeometry.Ilmanen1995.RegularBallUnmarkedEdgePatches
public import LeanGeometry.Ilmanen1995.MaterialSideGermGraphRayLabels
public import LeanGeometry.Ilmanen1995.MaterialConvexBankLift
import all LeanGeometry.Ilmanen1995.MaterialSideGermGraphRayLabels

/-! # The two original ports of a regular material vertex -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Metric Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "I" => unitInterval

namespace MaterialIntervalSubdivision

variable {M ι κ : Type*} [TopologicalSpace M]
  {α : ι → ℝ → M} {β : κ → ℝ → M} {V : Set M}
  {m : ι ⊕ κ → ℕ} {q : ∀ k, Fin (m k+1) → ℝ}

private def originalRefinedIndex (d : Σ k : ι, Fin (m (.inl k))) : Σ k, Fin (m k) :=
  ⟨.inl d.1,d.2⟩

private theorem originalRefinedIndex_injective :
    Injective (originalRefinedIndex (m := m)) := by
  rintro ⟨u,d⟩ ⟨v,e⟩ h
  have h' : Sum.inl u = Sum.inl v := congrArg Sigma.fst h
  obtain rfl := Sum.inl.inj h'
  have hd : d = e := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact congrArg (Sigma.mk u) hd

/-- Keep the original curves of a joint subdivision, retaining every
refined parameter and every physical mark. Slit edges in other faces
therefore do not enter the original-edge incidence labels. -/
public theorem restrict_original
    (data : MaterialIntervalSubdivision (Sum.elim α β) V m q) :
    MaterialIntervalSubdivision α V (fun k ↦ m (.inl k)) (fun k ↦ q (.inl k)) where
  ordered k := data.ordered (.inl k)
  times k := data.times (.inl k)
  nodes k := data.nodes (.inl k)
  cover k := data.cover (.inl k)
  embed d := data.embed (originalRefinedIndex d)
  carrier d := data.carrier (originalRefinedIndex d)
  interior d := data.interior (originalRefinedIndex d)
  ends d := data.ends (originalRefinedIndex d)
  avoids_marks d := data.avoids_marks (originalRefinedIndex d)
  avoids_ends d e := data.avoids_ends (originalRefinedIndex d) (originalRefinedIndex e)
  avoids_other d e h := data.avoids_other (originalRefinedIndex d) (originalRefinedIndex e)
    (fun he ↦ h (originalRefinedIndex_injective he))
  meet d e h := data.meet (originalRefinedIndex d) (originalRefinedIndex e)
    (fun he ↦ h (originalRefinedIndex_injective he))

/-- A vertex of the joint subdivision on an original closed refined
edge is already a vertex of the original-edge restriction. This
also applies when the same point is an endpoint of a slit. -/
public theorem mem_original_vertices_of_mem_original_carrier
    (data : MaterialIntervalSubdivision (Sum.elim α β) V m q) {x : M}
    (hx : x ∈ periodicGraphVertices (Sum.elim α β) q)
    (hCarrier : x ∈ ⋃ d : Σ k : ι, Fin (m (.inl k)),
      periodicGraphClosedEdge α (fun k ↦ q (.inl k)) d) :
    x ∈ periodicGraphVertices α (fun k ↦ q (.inl k)) := by
  obtain ⟨d,hd⟩ := mem_iUnion.mp hCarrier
  have hxD : x ∈ periodicGraphClosedEdge (Sum.elim α β) q (originalRefinedIndex d) := hd
  obtain ⟨b,hb,_⟩ := data.existsUnique_edgeEndpoint_of_mem_closedEdge_vertex
    (originalRefinedIndex d) hxD hx
  exact ⟨(d,b),hb⟩

end MaterialIntervalSubdivision

/-- A centered material chart at one regular original edge, on a
window where the chosen final face is a single half-rectangle. -/
public structure UnmarkedVertexBankChart {M : Type*} [TopologicalSpace M]
    (A G : Set M) (x : M) where
  chart : OpenPartialHomeomorph Plane M
  radius : ℝ
  radius_pos : 0 < radius
  center : chart 0 = x
  closed_box_source : Icc (-radius) radius ×ˢ Icc (-radius) radius ⊆ chart.source
  face_eq : (chart '' (Ioo (-radius) radius ×ˢ Ioo (-radius) radius)) ∩ A =
    chart '' (Ioo 0 radius ×ˢ Ioo (-radius) radius)
  graph_eq : (chart '' (Ioo (-radius) radius ×ˢ Ioo (-radius) radius)) ∩ G =
    chart '' ({0} ×ˢ Ioo (-radius) radius)

namespace UnmarkedVertexBankChart

variable {M : Type*} [TopologicalSpace M] {A G : Set M} {x : M} (B : UnmarkedVertexBankChart A G x)

local notation "e" => B.chart
local notation "R" => B.radius

/-- The physical square window of the selected face. -/
public abbrev window : Set M := e '' (Ioo (-R) R ×ˢ Ioo (-R) R)

/-- The open shore in the window. -/
public abbrev shore : Set M := e '' (Ioo 0 R ×ˢ Ioo (-R) R)

private theorem open_box_subset_source : Ioo (-R) R ×ˢ Ioo (-R) R ⊆ (e).source :=
  (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans B.closed_box_source

private theorem open_shore_subset_source : Ioo 0 R ×ˢ Ioo (-R) R ⊆ (e).source :=
  fun _ hz ↦ B.open_box_subset_source ⟨⟨(neg_neg_of_pos B.radius_pos).trans hz.1.1,hz.1.2⟩,hz.2⟩

/-- The two original tangent rays, indexed by their coordinate sign. -/
@[expose] public def unmarkedBankAxisPoint (s : Bool) (t : ℝ) : Plane :=
  (0,if s then t else -t)

/-- For either tangent direction a point of the ray lies on the actual
original graph and in the windowed shore closure. -/
public theorem axis_mem_window_graph_closure_shore {t : ℝ} (ht : t ∈ Ioo (-R) R) :
    e (0,t) ∈ B.window ∩ G ∩ closure B.shore := by
  have h0 : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_neg_of_pos B.radius_pos,B.radius_pos⟩
  have hS := B.open_box_subset_source (show ((0 : ℝ),t) ∈ Ioo (-R) R ×ˢ Ioo (-R) R from ⟨h0,ht⟩)
  refine ⟨B.graph_eq.symm ▸ (show e (0,t) ∈ e '' ({0} ×ˢ Ioo (-R) R) from
    mem_image_of_mem _ ⟨rfl,ht⟩),?_⟩
  apply mem_closure_image ((e).continuousAt hS)
  rw [closure_prod_eq,closure_Ioo B.radius_pos.ne]
  exact ⟨⟨le_rfl,B.radius_pos.le⟩,subset_closure ht⟩

/-- The same open shore can be centered at every point of its closure
within the window. Its small connected restrictions come from the
actual convex coordinate rectangle. -/
public noncomputable def centeredAt {y : M} (hyW : y ∈ B.window) (hyQ : y ∈ closure B.shore) :
    MaterialCenteredBankFamily A y Unit := by
  have hWO : IsOpen B.window := (e).isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo)
    B.open_box_subset_source
  have hQO : IsOpen B.shore := (e).isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo)
    B.open_shore_subset_source
  have hQC : IsConnected B.shore :=
    ((isConnected_Ioo B.radius_pos).prod (isConnected_Ioo (neg_lt_self B.radius_pos))).image _
      ((e).continuousOn.mono B.open_shore_subset_source)
  refine ⟨⟨B.window,hWO,hyW,fun _ ↦ B.shore,fun _ ↦ hQO,fun _ ↦ hQC,?_,?_⟩,fun _ ↦ hyQ,?_⟩
  · intro i j h
    exact (h (Subsingleton.elim i j)).elim
  · rw [iUnion_const]
    exact B.face_eq.symm
  · intro W hW hy
    obtain ⟨z,hz,rfl⟩ := hyW
    obtain ⟨V,hV,hV0,hSub,hConn⟩ := MaterialOpenChart.exists_connected_window_inter_image_convex e
      ((convex_Ioo _ _).prod (convex_Ioo _ _)) B.open_shore_subset_source
      (B.open_box_subset_source hz) hyQ (hW.inter hWO) ⟨hy,mem_image_of_mem _ hz⟩
    exact ⟨V,hV,hV0,hSub,fun _ ↦ hConn⟩

/-- The physical lift retains the same actual open-material shore at
each point, including both regular tangent rays and their shared tip. -/
public noncomputable def liftAt {y : M} (hyW : y ∈ B.window) (hyQ : y ∈ closure B.shore) :
    MaterialCutOpen A :=
  ⟨⟨y,closure_mono (B.face_eq.symm.trans_subset inter_subset_right) hyQ⟩,
    MaterialBankGerm.ofBank (B.centeredAt hyW hyQ) ()⟩

/-- A lift obtained from the physical window is on the actual shore. -/
public theorem liftAt_isOn {y : M} (hyW : y ∈ B.window) (hyQ : y ∈ closure B.shore) :
    (B.liftAt hyW hyQ).side.IsOn B.shore := by
  unfold liftAt
  rw [MaterialBankGerm.isOn_ofBank_iff]
  unfold centeredAt
  exact Eventually.of_forall fun _ h ↦ h

/-- The lift is continuous along any converging path within the local
bank closure. A topological limit is therefore a limit of actual
selected shores at the endpoint. -/
public theorem tendsto_liftAt {X : Type*} {l : Filter X} {g : X → M}
    (hW : ∀ t, g t ∈ B.window) (hQ : ∀ t, g t ∈ closure B.shore)
    {y : M} (hyW : y ∈ B.window) (hyQ : y ∈ closure B.shore) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun t ↦ B.liftAt (hW t) (hQ t)) l (𝓝 (B.liftAt hyW hyQ)) := by
  unfold liftAt
  apply MaterialCutOpen.tendsto_of_eventually_on_centered_bank
  · exact tendsto_subtype_rng.mpr hg
  · exact Eventually.of_forall fun t ↦ B.liftAt_isOn (hW t) (hQ t)

/-- The two physical tangent rays enumerate the original endpoint
ports in the shared subdivision. Only the original edges occur in
this equivalence. -/
public theorem exists_tangent_endpointEquiv [T2Space M]
    {ι : Type*} [Finite ι] {α : ι → ℝ → M} {V : Set M} {m : ι → ℕ}
    {q : ∀ j, Fin (m j+1) → ℝ} (data : MaterialIntervalSubdivision α V m q)
    (hGraph : (⋃ d : Σ j, Fin (m j), periodicGraphClosedEdge α q d) = G)
    (hx : x ∈ periodicGraphVertices α q) {δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    ∃ ports : Bool ≃ {d : (Σ j, Fin (m j)) × Bool // periodicEdgeEndpoint α q d = x},
      ∀ s, ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧
        MapsTo (fun t ↦ e (unmarkedBankAxisPoint s t)) (Ioo 0 ε)
          (periodicGraphOpenEdge α q (ports s).val.1) := by
  let g (s : Bool) (t : ℝ) := e (unmarkedBankAxisPoint s t)
  have hAxis (s : Bool) (t : ℝ) (ht : t ∈ Icc 0 δ) :
      (if s then t else -t) ∈ Ioo (-R) R := by
    cases s
    · exact ⟨neg_lt_neg (ht.2.trans_lt hδR),(neg_nonpos.mpr ht.1).trans_lt B.radius_pos⟩
    · exact ⟨(neg_neg_of_pos B.radius_pos).trans_le ht.1,ht.2.trans_lt hδR⟩
  have h0 : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_neg_of_pos B.radius_pos,B.radius_pos⟩
  have hS (s : Bool) : MapsTo (unmarkedBankAxisPoint s) (Icc 0 δ) (e).source :=
    fun t ht ↦ B.open_box_subset_source ⟨h0,hAxis s t ht⟩
  have hC (s : Bool) : Continuous (unmarkedBankAxisPoint s) := by
    cases s
    · exact continuous_const.prodMk continuous_neg
    · exact continuous_const.prodMk continuous_id
  have hStart (s : Bool) : g s 0 = x := by
    change e (unmarkedBankAxisPoint s 0) = x
    rw [show unmarkedBankAxisPoint s 0 = 0 by cases s <;> simp [unmarkedBankAxisPoint]]
    exact B.center
  have hGraphMap (s : Bool) : MapsTo (g s) (Ioo 0 δ)
      (⋃ d : Σ j, Fin (m j), periodicGraphClosedEdge α q d) := by
    intro t ht
    rw [hGraph]
    exact (B.axis_mem_window_graph_closure_shore (hAxis s t (Ioo_subset_Icc_self ht))).1.2
  have hNe (s : Bool) (t : ℝ) (ht : t ∈ Ioc 0 δ) : g s t ≠ x := by
    intro h
    have he : unmarkedBankAxisPoint s t = 0 := (e).injOn (hS s (Ioc_subset_Icc_self ht))
      (B.open_box_subset_source ⟨h0,h0⟩) (h.trans B.center.symm)
    cases s <;> simpa [unmarkedBankAxisPoint,ht.1.ne'] using congrArg Prod.snd he
  have hDis : Pairwise fun a b ↦ Disjoint (g a '' Ioo 0 δ) (g b '' Ioo 0 δ) := by
    intro a b hab
    refine disjoint_left.mpr ?_
    rintro _ ⟨t,ht,rfl⟩ ⟨u,hu,he⟩
    have heq := congrArg Prod.snd ((e).injOn (hS b (Ioo_subset_Icc_self hu))
      (hS a (Ioo_subset_Icc_self ht)) he)
    cases a <;> cases b <;> first
    | exact hab rfl
    | simp [unmarkedBankAxisPoint] at heq
      linarith [ht.1,hu.1]
  refine data.exists_materialRay_endpointEquiv hδ
    (fun s ↦ (e).continuousOn.comp (hC s).continuousOn (hS s)) hStart hx hGraphMap hNe hDis ?_
  let T := Ioo (-δ) δ ×ˢ Ioo (-δ) δ
  have hTR : T ⊆ Ioo (-R) R ×ˢ Ioo (-R) R := by
    have h : Ioo (-δ) δ ⊆ Ioo (-R) R :=
      fun _ hz ↦ ⟨(neg_lt_neg hδR).trans hz.1,hz.2.trans hδR⟩
    exact Set.prod_mono h h
  have hNow : e '' T ∈ 𝓝 x :=
    ((e).isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo)
      (hTR.trans B.open_box_subset_source)).mem_nhds
        ⟨0,⟨⟨neg_neg_of_pos hδ,hδ⟩,⟨neg_neg_of_pos hδ,hδ⟩⟩,B.center⟩
  filter_upwards [hNow] with y hy hyG hyx
  obtain ⟨z,hz,rfl⟩ := hy
  have hHit : e z ∈ B.window ∩ G := ⟨mem_image_of_mem _ (hTR hz),hGraph ▸ hyG⟩
  rw [B.graph_eq] at hHit
  obtain ⟨v,hv,he⟩ := hHit
  have hv' : v.1 = 0 := hv.1
  have hzEq := (e).injOn (B.open_box_subset_source ⟨hv'.symm ▸ h0,hv.2⟩)
    (B.open_box_subset_source (hTR hz)) he
  subst v
  have hz0 : z.2 ≠ 0 := by
    intro hs
    have he0 : z = 0 := Prod.ext hv' hs
    exact hyx ((congrArg e he0).trans B.center)
  rcases lt_or_gt_of_ne hz0 with hn | hp
  · refine mem_iUnion.mpr ⟨false,-z.2,⟨neg_pos.mpr hn,neg_lt.mp hz.2.1⟩,?_⟩
    exact congrArg e (show unmarkedBankAxisPoint false (-z.2) = z from
      Prod.ext hv'.symm (neg_neg z.2))
  · exact mem_iUnion.mpr ⟨true,z.2,⟨hp,hz.2.2⟩,congrArg e (Prod.ext hv'.symm rfl)⟩

end UnmarkedVertexBankChart

namespace RegularBallCoordinateArrangement

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ} (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

/-- In a genuine native chart, one regular active score gives a
material half-window. The window excludes the chosen face's slits
and keeps the two original tangent rays even if another face was cut
at the same point. -/
public theorem exists_unmarkedVertexBankChart (hr : 0 ≤ r)
    (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U)
    (j : ℕ) (hChart : F.chart f = materialComplexChart (S.charts j))
    (i : Option (Fin D.n)) (hC2 : ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    {x : M} (hx : x ∈ closure (connectedComponentIn U (F.representative f).val))
    (hi : D.score i x = 0) (hOnly : ∀ k, k ≠ i → D.score k x ≠ 0)
    (hNo : x ∉ F.closedFaceSlits f) :
    ∃ B : UnmarkedVertexBankChart (F.finalFace f) D.graph x,
      ContDiffOn ℝ 2 ((S.charts j) ∘ B.chart)
        (Icc 0 B.radius ×ˢ Icc (-B.radius) B.radius) := by
  obtain ⟨e,δ,hδ,_,_,_,he0,heS,hQ,_,_,_,hSmooth,_,_,hFace,hGraph,_⟩ :=
    D.exists_C2_unmarked_original_edge_patch hr F f j hChart i hC2 hx hi hOnly hNo
  let a := S.charts j
  let φ := e.symm.trans a.symm
  have hCS : closure (connectedComponentIn U (F.representative f).val) ⊆ a.source := by
    have h := F.closure_source f
    rw [hChart,materialComplexChart_source] at h
    exact h
  have h0E : (0 : Plane) ∈ e.target := hQ ⟨⟨le_rfl,hδ.le⟩,⟨neg_nonpos.mpr hδ.le,hδ.le⟩⟩
  have h0φ : (0 : Plane) ∈ φ.source := ⟨h0E,heS (e.map_target h0E)⟩
  have hφ0 : φ 0 = x := by
    change a.symm (e.symm 0) = x
    rw [he0,a.left_inv (hCS hx)]
  obtain ⟨d,hd,hdS⟩ := Metric.mem_nhds_iff.mp (φ.open_source.mem_nhds h0φ)
  let b := min δ d / 2
  have hMin : 0 < min δ d := lt_min hδ hd
  have hb : 0 < b := half_pos hMin
  have hbδ : b < δ := (half_lt_self hMin).trans_le (min_le_left _ _)
  have hbd : b < d := (half_lt_self hMin).trans_le (min_le_right _ _)
  let K := Icc (-b) b ×ˢ Icc (-b) b
  let W := Ioo (-b) b ×ˢ Ioo (-b) b
  have hKS : K ⊆ φ.source := by
    intro z hz
    apply hdS
    change z ∈ Metric.ball ((0 : ℝ),(0 : ℝ)) d
    rw [← ball_prod_same,Real.ball_eq_Ioo,zero_sub,zero_add]
    have h : Icc (-b) b ⊆ Ioo (-d) d :=
      fun _ hu ↦ ⟨(neg_lt_neg hbd).trans_le hu.1,hu.2.trans_lt hbd⟩
    exact ⟨h hz.1,h hz.2⟩
  have hWS : W ⊆ φ.source := (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hKS
  have hWδ : W ⊆ Ioo (-δ) δ ×ˢ Ioo (-δ) δ := by
    have h : Ioo (-b) b ⊆ Ioo (-δ) δ :=
      fun _ hz ↦ ⟨(neg_lt_neg hbδ).trans hz.1,hz.2.trans hbδ⟩
    exact Set.prod_mono h h
  have hInverse (z : Plane) (hz : z ∈ φ.source) : a (φ z) = e.symm z :=
    a.right_inv hz.2
  have hSource (z : Plane) (hz : z ∈ φ.source) : φ z ∈ a.source :=
    a.map_target hz.2
  have hFaceRead (z : Plane) (hz : z ∈ W) : φ z ∈ F.finalFace f ↔ 0 < z.1 := by
    have hzS := hWS hz
    have hz' := hWδ hz
    have haW : e.symm z ∈ e.symm '' (Ioo (-δ) δ ×ˢ Ioo (-δ) δ) :=
      mem_image_of_mem _ hz'
    constructor
    · intro h
      have hF : e.symm z ∈ a '' F.finalFace f := ⟨φ z,h,hInverse z hzS⟩
      have hPair : e.symm z ∈ (e.symm '' (Ioo (-δ) δ ×ˢ Ioo (-δ) δ)) ∩ (a '' F.finalFace f) := ⟨haW,hF⟩
      rw [hFace] at hPair
      obtain ⟨u,hu,he⟩ := hPair
      have huT := hQ ⟨Ioo_subset_Icc_self hu.1,Ioo_subset_Icc_self hu.2⟩
      exact (e.symm.injOn huT hzS.1 he) ▸ hu.1.1
    · intro h
      have hO : e.symm z ∈ e.symm '' (Ioo 0 δ ×ˢ Ioo (-δ) δ) :=
        mem_image_of_mem _ ⟨⟨h,hz'.1.2⟩,hz'.2⟩
      have hPair : e.symm z ∈ (e.symm '' (Ioo (-δ) δ ×ˢ Ioo (-δ) δ)) ∩ (a '' F.finalFace f) := hFace.symm ▸ hO
      obtain ⟨u,hu,he⟩ := hPair.2
      have huS := hCS (subset_closure hu.1)
      exact (a.injOn huS (hSource z hzS) (he.trans (hInverse z hzS).symm)) ▸ hu
  have hGraphRead (z : Plane) (hz : z ∈ W) : φ z ∈ D.graph ↔ z.1 = 0 := by
    have hzS := hWS hz
    have hz' := hWδ hz
    have haW : e.symm z ∈ e.symm '' (Ioo (-δ) δ ×ˢ Ioo (-δ) δ) :=
      mem_image_of_mem _ hz'
    constructor
    · intro h
      have hG : e.symm z ∈ a '' (D.graph ∩ a.source) := ⟨φ z,⟨h,hSource z hzS⟩,hInverse z hzS⟩
      have hPair : e.symm z ∈ (e.symm '' (Ioo (-δ) δ ×ˢ Ioo (-δ) δ)) ∩ (a '' (D.graph ∩ a.source)) := ⟨haW,hG⟩
      rw [hGraph] at hPair
      obtain ⟨u,hu,he⟩ := hPair
      have hu0 : u.1 = 0 := hu.1
      have huT := hQ ⟨hu0.symm ▸ ⟨le_rfl,hδ.le⟩,Ioo_subset_Icc_self hu.2⟩
      exact (e.symm.injOn huT hzS.1 he) ▸ hu0
    · intro h
      have hO : e.symm z ∈ e.symm '' ({0} ×ˢ Ioo (-δ) δ) := mem_image_of_mem _ ⟨h,hz'.2⟩
      have hPair : e.symm z ∈ (e.symm '' (Ioo (-δ) δ ×ˢ Ioo (-δ) δ)) ∩ (a '' (D.graph ∩ a.source)) := hGraph.symm ▸ hO
      obtain ⟨u,hu,he⟩ := hPair.2
      exact (a.injOn hu.2 (hSource z hzS) (he.trans (hInverse z hzS).symm)) ▸ hu.1
  refine ⟨⟨φ,b,hb,hφ0,hKS,?_,?_⟩,?_⟩
  · ext z
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,h⟩
      exact mem_image_of_mem _ ⟨⟨(hFaceRead u hu).mp h,hu.1.2⟩,hu.2⟩
    · rintro ⟨u,hu,rfl⟩
      have huW : u ∈ W := ⟨⟨(neg_neg_of_pos hb).trans hu.1.1,hu.1.2⟩,hu.2⟩
      exact ⟨mem_image_of_mem _ huW,(hFaceRead u huW).mpr hu.1.1⟩
  · ext z
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,h⟩
      exact mem_image_of_mem _ ⟨(hGraphRead u hu).mp h,hu.2⟩
    · rintro ⟨u,hu,rfl⟩
      have hU0 : u.1 = 0 := hu.1
      have huW : u ∈ W := ⟨hU0.symm ▸ ⟨neg_neg_of_pos hb,hb⟩,hu.2⟩
      exact ⟨mem_image_of_mem _ huW,(hGraphRead u huW).mpr hU0⟩
  · refine (hSmooth.mono (Set.prod_mono (Icc_subset_Icc le_rfl hbδ.le)
      (Icc_subset_Icc (neg_le_neg hbδ.le) hbδ.le))).congr ?_
    intro z hz
    exact hInverse z (hKS ⟨⟨(neg_nonpos.mpr hb.le).trans hz.1.1,hz.1.2⟩,hz.2⟩)

/-- At a regular original common-refined vertex unmarked in the selected
face, its two original edge ports lift to the same shore. This also
covers a seam or a vertex at which only the opposite face has a slit.
The parameter of the incoming path is read with the opposite orientation. -/
public theorem exists_unmarked_original_vertex_bank_limits [T2Space M]
    (hr : 0 ≤ r) (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U)
    (j : ℕ) (hChart : F.chart f = materialComplexChart (S.charts j))
    (i : Option (Fin D.n)) (hC2 : ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    {x : M} (hx : x ∈ closure (connectedComponentIn U (F.representative f).val))
    (hi : D.score i x = 0) (hOnly : ∀ k, k ≠ i → D.score k x ≠ 0)
    (hNo : x ∉ F.closedFaceSlits f)
    {ι : Type*} [Finite ι] {α : ι → ℝ → M} {V : Set M} {m : ι ⊕ F.Cut → ℕ}
    {q : ∀ k, Fin (m k+1) → ℝ}
    (data : MaterialIntervalSubdivision (Sum.elim α F.path) V m q)
    (hOld : (⋃ k, α k '' I) = D.graph)
    (hVertex : x ∈ periodicGraphVertices (Sum.elim α F.path) q) :
    let OrigEdge := Σ k : ι, Fin (m (.inl k))
    let fullPort (d : OrigEdge × Bool) : (Σ k, Fin (m k)) × Bool :=
      (⟨Sum.inl d.1.1,d.1.2⟩,d.2)
    let path := slitDirectedEdgePath (materialSlitEdgePath (Sum.elim α F.path) q)
    ∃ (B : UnmarkedVertexBankChart (F.finalFace f) D.graph x)
      (c : MaterialCutOpen (F.finalFace f)),
      ContDiffOn ℝ 2 ((S.charts j) ∘ B.chart)
        (Icc 0 B.radius ×ˢ Icc (-B.radius) B.radius) ∧
      c.project.val = x ∧ c.side.IsOn B.shore ∧
      ∃ ports : Bool ≃
        {d : OrigEdge × Bool // periodicEdgeEndpoint α (fun k ↦ q (.inl k)) d = x},
        (∀ s, periodicEdgeEndpoint (Sum.elim α F.path) q (fullPort (ports s).val) = x) ∧
        ∀ s, ∃ (η : ℝ) (_hη : 0 < η) (hη1 : η ≤ 1)
          (L : ↥(Ioo (0 : ℝ) η) → MaterialCutOpen (F.finalFace f)),
          let τ (t : ↥(Ioo (0 : ℝ) η)) : I := ⟨t.val,t.property.1.le,t.property.2.le.trans hη1⟩
          Continuous L ∧
          (∀ t, (L t).project.val = path (fullPort (ports s).val) (τ t) ∧
            (L t).project.val = path (slitDartReverse _ (fullPort (ports s).val))
              (unitInterval.symm (τ t)) ∧
            (L t).side.IsOn B.shore) ∧
          Tendsto L (Filter.comap Subtype.val (𝓝 (0 : ℝ))) (𝓝 c) := by
  intro OrigEdge fullPort path
  obtain ⟨B,hSmooth⟩ := D.exists_unmarkedVertexBankChart hr F f j hChart i hC2 hx hi hOnly hNo
  let data₀ := data.restrict_original
  have hG : (⋃ d : OrigEdge, periodicGraphClosedEdge α (fun k ↦ q (.inl k)) d) = D.graph := by
    refine Eq.trans ?_ hOld
    ext z
    constructor
    · intro hz
      obtain ⟨⟨k,t⟩,ht⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨k,(data₀.cover k).symm ▸ mem_iUnion.mpr ⟨t,ht⟩⟩
    · intro hz
      obtain ⟨k,hk⟩ := mem_iUnion.mp hz
      obtain ⟨t,ht⟩ := mem_iUnion.mp (data₀.cover k ▸ hk)
      exact mem_iUnion.mpr ⟨⟨k,t⟩,ht⟩
  have hxGraph : x ∈ D.graph := mem_iUnion.mpr ⟨i,hi⟩
  have hxVert := data.mem_original_vertices_of_mem_original_carrier hVertex
    (hG.symm ▸ hxGraph)
  let δ := B.radius/2
  have hδ : 0 < δ := half_pos B.radius_pos
  have hδR : δ < B.radius := half_lt_self B.radius_pos
  obtain ⟨ports,hPorts⟩ := B.exists_tangent_endpointEquiv data₀ hG hxVert hδ hδR
  have hPort (s : Bool) :
      periodicEdgeEndpoint (Sum.elim α F.path) q (fullPort (ports s).val) = x := (ports s).property
  have h0 : (0 : ℝ) ∈ Ioo (-B.radius) B.radius := ⟨neg_neg_of_pos B.radius_pos,B.radius_pos⟩
  have hxBank := (congrArg (fun z : M ↦ z ∈ B.window ∩ D.graph ∩ closure B.shore) B.center).mp
    (B.axis_mem_window_graph_closure_shore h0)
  let c := B.liftAt hxBank.1.1 hxBank.2
  refine ⟨B,c,hSmooth,rfl,B.liftAt_isOn hxBank.1.1 hxBank.2,ports,hPort,fun s ↦ ?_⟩
  obtain ⟨ε,hε,hεδ,hMap⟩ := hPorts s
  let g (t : ℝ) := B.chart (UnmarkedVertexBankChart.unmarkedBankAxisPoint s t)
  have hAxis (t : ℝ) (ht : t ∈ Icc 0 ε) : (if s then t else -t) ∈ Ioo (-B.radius) B.radius := by
    have hUpper := (ht.2.trans hεδ).trans_lt hδR
    cases s
    · exact ⟨neg_lt_neg hUpper,(neg_nonpos.mpr ht.1).trans_lt B.radius_pos⟩
    · exact ⟨(neg_neg_of_pos B.radius_pos).trans_le ht.1,hUpper⟩
  have hGC : Continuous (UnmarkedVertexBankChart.unmarkedBankAxisPoint s) := by
    cases s
    · exact continuous_const.prodMk continuous_neg
    · exact continuous_const.prodMk continuous_id
  have hCont : ContinuousOn g (Icc 0 ε) := B.chart.continuousOn.comp hGC.continuousOn
    (fun t ht ↦ B.open_box_subset_source ⟨h0,hAxis t ht⟩)
  have hg0 : g 0 = x := by
    change B.chart (UnmarkedVertexBankChart.unmarkedBankAxisPoint s 0) = x
    rw [show UnmarkedVertexBankChart.unmarkedBankAxisPoint s 0 = 0 by
      cases s <;> simp [UnmarkedVertexBankChart.unmarkedBankAxisPoint]]
    exact B.center
  obtain ⟨η,hη,hη1,hTail⟩ := data₀.exists_directedTail_subset_materialRay (ports s).val
    hε hCont (hg0.trans (ports s).property.symm) hMap
  let τ (t : ↥(Ioo (0 : ℝ) η)) : I := ⟨t.val,t.property.1.le,t.property.2.le.trans hη1⟩
  let z (t : ↥(Ioo (0 : ℝ) η)) := path (fullPort (ports s).val) (τ t)
  have hLocal (t : ↥(Ioo (0 : ℝ) η)) : z t ∈ B.window ∩ closure B.shore := by
    have ht : z t ∈ g '' Ioo 0 ε := hTail (τ t) t.property
    obtain ⟨u,hu,he⟩ := ht
    have h := B.axis_mem_window_graph_closure_shore (hAxis u (Ioo_subset_Icc_self hu))
    have h' : g u ∈ B.window ∩ closure B.shore := ⟨h.1.1,h.2⟩
    exact he ▸ h'
  let L (t : ↥(Ioo (0 : ℝ) η)) := B.liftAt (hLocal t).1 (hLocal t).2
  have hτ : Continuous τ := continuous_subtype_val.subtype_mk _
  have hZ : Continuous z := (data₀.directedPath_embedding (ports s).val).continuous.comp hτ
  refine ⟨η,hη,hη1,L,?_,?_,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro t
    exact B.tendsto_liftAt (fun u ↦ (hLocal u).1) (fun u ↦ (hLocal u).2)
      (hLocal t).1 (hLocal t).2 hZ.continuousAt
  · intro t
    refine ⟨rfl,?_,B.liftAt_isOn (hLocal t).1 (hLocal t).2⟩
    dsimp only [L,UnmarkedVertexBankChart.liftAt,path,z]
    rw [slitDirectedEdgePath_reverse,unitInterval.symm_symm]
  · have hτ0 : Tendsto τ (Filter.comap Subtype.val (𝓝 (0 : ℝ))) (𝓝 (0 : I)) := by
      apply tendsto_subtype_rng.mpr
      exact tendsto_comap
    have hZ0 : path (fullPort (ports s).val) 0 = x :=
      (data₀.directedPath_start (ports s).val).trans (ports s).property
    have hLimit := ((data₀.directedPath_embedding (ports s).val).continuous.tendsto 0).comp hτ0
    have hZLimit : Tendsto z (Filter.comap Subtype.val (𝓝 (0 : ℝ))) (𝓝 x) :=
      (congrArg (fun y : M ↦ Tendsto z (Filter.comap Subtype.val (𝓝 (0 : ℝ))) (𝓝 y)) hZ0).mp hLimit
    exact B.tendsto_liftAt (fun t ↦ (hLocal t).1) (fun t ↦ (hLocal t).2)
      hxBank.1.1 hxBank.2 hZLimit

end RegularBallCoordinateArrangement

namespace MaterialFaceSlitFamily

/-- The same material graph vertex can belong to two different
face closures. At that physical point their actual open bank germs
are different, even when both banks use the same refined edge node. -/
public theorem not_eventuallyEq_banks_of_distinct_final_faces
    {M : Type*} [TopologicalSpace M] {U : Set M}
    (F : MaterialFaceSlitFamily U) {f g : ConnectedComponents ↥U} (hfg : f ≠ g)
    {x : M} {ι κ : Type}
    (B : MaterialCenteredBankFamily (F.finalFace f) x ι)
    (C : MaterialCenteredBankFamily (F.finalFace g) x κ) (i : ι) (j : κ) :
    ¬ B.banks.bank i =ᶠ[𝓝 x] C.banks.bank j := by
  intro h
  obtain ⟨z,hz,hEq⟩ := ((mem_closure_iff_frequently.mp (B.approaches i)).and_eventually h).exists
  have hf : z ∈ F.finalFace f :=
    ((B.banks.union_bank ▸ subset_iUnion B.banks.bank i).trans inter_subset_right) hz
  have hz' : z ∈ C.banks.bank j := hEq.mp hz
  have hg : z ∈ F.finalFace g :=
    ((C.banks.union_bank ▸ subset_iUnion C.banks.bank j).trans inter_subset_right) hz'
  exact hfg ((F.label_eq_of_mem_finalFace f hf).symm.trans (F.label_eq_of_mem_finalFace g hg))

end MaterialFaceSlitFamily

end LeanGeometry.Ilmanen1995
