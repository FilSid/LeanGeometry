module

public import LeanGeometry.Ilmanen1995.RegularBallFaceCrosscuts
public import LeanGeometry.Ilmanen1995.EmbeddedPeriodicEdgeGraph
public import LeanGeometry.Ilmanen1995.PlanarCrosscutContacts
public import LeanGeometry.Ilmanen1995.MinimizingPlanarCrosscutChain

/-! # One finite family of actual slits on a regular material ball cut -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Set Topology

local notation "Plane" => ℝ × ℝ
local notation "I" => Set.Icc (0 : ℝ) 1
local notation "I°" => Set.Ioo (0 : ℝ) 1

/-- A choice of chart and an actual crosscut chain in each material
component. The chart contains the full face closure and every closed
segment, so contacts can be read in the true material surface. -/
public structure MaterialFaceSlitFamily {M : Type*} [TopologicalSpace M] (U : Set M) where
  representative : ConnectedComponents ↥U → U
  represents : RightInverse representative ConnectedComponents.mk
  chart : ConnectedComponents ↥U → OpenPartialHomeomorph M ℂ
  cuts : ConnectedComponents ↥U → List (ℂ × ℂ)
  closure_source (f) : closure (connectedComponentIn U (representative f).val) ⊆ (chart f).source
  chain (f) : ProperPlanarCrosscutChain (chart f '' connectedComponentIn U (representative f).val) (cuts f)
  final_complement (f) : IsConnected
    (planarCrosscutDomain (chart f '' connectedComponentIn U (representative f).val) (cuts f))ᶜ
  segment_target (f) (j : Fin (cuts f).length) :
    segment ℝ ((cuts f)[j.val]).1 ((cuts f)[j.val]).2 ⊆ (chart f).target
  interior_face (f) (j : Fin (cuts f).length) :
    (chart f).symm '' openSegment ℝ ((cuts f)[j.val]).1 ((cuts f)[j.val]).2 ⊆
      connectedComponentIn U (representative f).val
  embedding (f) (j : Fin (cuts f).length) : IsClosedEmbedding
    (fun t : I ↦ (chart f).symm (lineMap ((cuts f)[j.val]).1 ((cuts f)[j.val]).2 t.val))

namespace MaterialFaceSlitFamily

variable {M : Type*} [TopologicalSpace M] {U : Set M}

/-- Index each slit by its actual material face and its time of insertion. -/
public abbrev Cut (F : MaterialFaceSlitFamily U) := Σ f, Fin (F.cuts f).length

/-- The physical slit parametrization. The parameter is taken in the chart
chosen for that slit, and the restricted closed path stays in the chart. -/
@[expose] public noncomputable def path (F : MaterialFaceSlitFamily U) (d : F.Cut) (t : ℝ) : M :=
  (F.chart d.1).symm (lineMap ((F.cuts d.1)[d.2.val]).1 ((F.cuts d.1)[d.2.val]).2 t)

private theorem list_eq_take_get_drop {A : Type*} (L : List A) (j : Fin L.length) :
    L = L.take j.val ++ L[j.val] :: L.drop (j.val+1) := by
  nth_rw 1 [← List.take_append_drop j.val L]
  rw [List.drop_eq_getElem_cons j.isLt]

private theorem mem_take_of_fin_lt {A : Type*} (L : List A) {j k : Fin L.length} (hj : j < k) :
    L[j.val] ∈ L.take k.val :=
  List.mem_take_iff_getElem.mpr ⟨j.val, lt_min hj j.isLt,rfl⟩

/-- The physical open path is exactly the image of the open straight
segment in the selected cut chart. -/
public theorem image_open_path (F : MaterialFaceSlitFamily U) (d : F.Cut) :
    F.path d '' I° = (F.chart d.1).symm ''
      openSegment ℝ ((F.cuts d.1)[d.2.val]).1 ((F.cuts d.1)[d.2.val]).2 := by
  rw [openSegment_eq_image_lineMap, image_image]
  rfl

/-- The original chart also reads the two physical endpoints of the
closed path without identifying the two traversal directions. -/
public theorem image_closed_path (F : MaterialFaceSlitFamily U) (d : F.Cut) :
    F.path d '' I = (F.chart d.1).symm ''
      segment ℝ ((F.cuts d.1)[d.2.val]).1 ((F.cuts d.1)[d.2.val]).2 := by
  rw [segment_eq_image_lineMap, image_image]
  rfl

public theorem open_path_subset_face (F : MaterialFaceSlitFamily U) (d : F.Cut) :
    F.path d '' I° ⊆ connectedComponentIn U (F.representative d.1).val := by
  rw [F.image_open_path]
  exact F.interior_face d.1 d.2

private theorem unitInterval_open_dense : closure {t : I | t.val ∈ I°} = univ := by
  have h : (Subtype.val : I → ℝ) '' {t : I | t.val ∈ I°} = I° := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨t,ht,rfl⟩
      exact ht
    · intro t ht
      exact ⟨⟨t,Ioo_subset_Icc_self ht⟩,ht,rfl⟩
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,h,closure_Ioo zero_ne_one]
  exact eq_univ_of_forall fun t ↦ t.property

/-- The closed material slit stays in the closure of its original face,
including when an endpoint is on a prior slit in the same face. -/
public theorem closed_path_subset_face_closure (F : MaterialFaceSlitFamily U) (d : F.Cut) :
    F.path d '' I ⊆ closure (connectedComponentIn U (F.representative d.1).val) := by
  rintro _ ⟨t,ht,rfl⟩
  let p : I → M := fun s ↦ F.path d s.val
  have hC : Continuous p := (F.embedding d.1 d.2).continuous
  have hImage : p '' {s : I | s.val ∈ I°} ⊆ connectedComponentIn U (F.representative d.1).val := by
    rintro _ ⟨s,hs,rfl⟩
    exact F.open_path_subset_face d ⟨s.val,hs,rfl⟩
  apply closure_mono hImage
  apply image_closure_subset_closure_image hC
  exact ⟨⟨t,ht⟩,by rw [unitInterval_open_dense]; trivial,rfl⟩

/-- Slits inserted in distinct original faces cannot even touch an
open slit of the other face. Relative closedness is taken in the
original graph complement. -/
public theorem disjoint_open_path_closed_path_of_face_ne (F : MaterialFaceSlitFamily U)
    {d e : F.Cut} (h : d.1 ≠ e.1) : Disjoint (F.path d '' I°) (F.path e '' I) := by
  refine disjoint_left.mpr fun x hx hy ↦ ?_
  have hxD := F.open_path_subset_face d hx
  have hxU : x ∈ U := connectedComponentIn_subset U _ hxD
  have hxE := closure_connectedComponentIn_inter_subset
    ⟨F.closed_path_subset_face_closure e hy,hxU⟩
  rw [connectedComponentIn_eq_image (F.representative d.1).property] at hxD
  rw [connectedComponentIn_eq_image (F.representative e.1).property] at hxE
  obtain ⟨xd,hd,hxd⟩ := hxD
  obtain ⟨xe,he,hxe⟩ := hxE
  have heq : xd = xe := Subtype.ext (hxd.trans hxe.symm)
  have hd' := ConnectedComponents.coe_eq_coe'.2 hd
  have he' := ConnectedComponents.coe_eq_coe'.2 he
  exact h ((F.represents d.1).symm.trans (hd'.symm.trans
    ((congrArg ConnectedComponents.mk heq).trans (he'.trans (F.represents e.1)))))

/-- A strictly later slit in the same face avoids the full older
material slit along its open interval. Both paths are read in the
same actual chart and its genuine target. -/
public theorem disjoint_open_path_closed_path_of_earlier (F : MaterialFaceSlitFamily U)
    (f : ConnectedComponents ↥U) {j k : Fin (F.cuts f).length} (hjk : j < k) :
    Disjoint (F.path ⟨f,k⟩ '' I°) (F.path ⟨f,j⟩ '' I) := by
  let L := F.cuts f
  let P := F.chart f '' connectedComponentIn U (F.representative f).val
  have hChain : ProperPlanarCrosscutChain P (L.take k.val ++ L[k.val] :: L.drop (k.val+1)) :=
    list_eq_take_get_drop L k ▸ F.chain f
  have hNo := (hChain.openSegment_avoids_earlier).2 L[j.val]
    (mem_take_of_fin_lt L hjk)
  rw [F.image_open_path,F.image_closed_path]
  refine disjoint_left.mpr ?_
  rintro x ⟨s,hs,rfl⟩ ⟨t,ht,hEq⟩
  have hsT := F.segment_target f k (openSegment_subset_segment ℝ _ _ hs)
  have htT := F.segment_target f j ht
  exact disjoint_left.mp hNo hs ((F.chart f).symm.injOn htT hsT hEq ▸ ht)

public theorem open_paths_pairwise_disjoint (F : MaterialFaceSlitFamily U) :
    Pairwise (Disjoint on fun d : F.Cut ↦ F.path d '' I°) := by
  rintro ⟨f,j⟩ ⟨g,k⟩ hne
  by_cases hf : f = g
  · subst g
    have hjk : j ≠ k := fun h ↦ hne (h ▸ rfl)
    rcases lt_or_gt_of_ne hjk with h | h
    · exact ((F.disjoint_open_path_closed_path_of_earlier f h).mono_right
        (image_mono Ioo_subset_Icc_self)).symm
    · exact (F.disjoint_open_path_closed_path_of_earlier f h).mono_right (image_mono Ioo_subset_Icc_self)
  · exact (F.disjoint_open_path_closed_path_of_face_ne hf).mono_right (image_mono Ioo_subset_Icc_self)

/-- The physical set of slit endpoints is taken across all faces at once. -/
@[expose] public noncomputable def endpoints (F : MaterialFaceSlitFamily U) : Set M :=
  range fun d : F.Cut × Bool ↦ F.path d.1 (if d.2 then 1 else 0)

public theorem finite_endpoints (F : MaterialFaceSlitFamily U) [Finite (ConnectedComponents ↥U)] :
    F.endpoints.Finite := finite_range _

private theorem closed_path_subset_open_path_union_endpoints (F : MaterialFaceSlitFamily U) (d : F.Cut) :
    F.path d '' I ⊆ F.path d '' I° ∪ F.endpoints := by
  rintro _ ⟨t,ht,rfl⟩
  by_cases h₀ : t = 0
  · subst t
    exact Or.inr ⟨(d,false),rfl⟩
  by_cases h₁ : t = 1
  · subst t
    exact Or.inr ⟨(d,true),rfl⟩
  exact Or.inl ⟨t,⟨lt_of_le_of_ne ht.1 (Ne.symm h₀), lt_of_le_of_ne ht.2 h₁⟩,rfl⟩

/-- Every contact between distinct actual slits is a marked physical
endpoint, including contacts between slits in different charts. -/
public theorem inter_closed_paths_subset_endpoints (F : MaterialFaceSlitFamily U)
    {d e : F.Cut} (h : d ≠ e) :
    (F.path d '' I ∩ F.path e '' I) ⊆ F.endpoints := by
  intro x hx
  rcases F.closed_path_subset_open_path_union_endpoints d hx.1 with hd | hd
  · rcases F.closed_path_subset_open_path_union_endpoints e hx.2 with he | he
    · exact (disjoint_left.mp (F.open_paths_pairwise_disjoint h) hd he).elim
    · exact he
  · exact hd


private theorem mem_planarCrosscutDomain_iff {P : Set ℂ} {cuts : List (ℂ × ℂ)} {z : ℂ} :
    z ∈ planarCrosscutDomain P cuts ↔
      z ∈ P ∧ ∀ d ∈ cuts, z ∉ segment ℝ d.1 d.2 := by
  induction cuts generalizing P with
  | nil => simp [planarCrosscutDomain]
  | cons d cuts ih =>
    rw [planarCrosscutDomain,ih]
    constructor
    · rintro ⟨⟨hP,hd⟩,hOld⟩
      refine ⟨hP,fun e he ↦ ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact hd
      · exact hOld e he
    · rintro ⟨hP,hOld⟩
      exact ⟨⟨hP,hOld d List.mem_cons_self⟩,fun e he ↦ hOld e (List.mem_cons_of_mem d he)⟩

/-- Transporting a planar cut prefix back to the material surface is
exactly removal of the same closed physical slit paths from the face. -/
public theorem image_planarCutPrefix_eq_material_sdiff (F : MaterialFaceSlitFamily U)
    (f : ConnectedComponents ↥U) (m : ℕ) :
    let C := connectedComponentIn U (F.representative f).val
    (F.chart f).symm '' planarCrosscutDomain (F.chart f '' C) ((F.cuts f).take m) =
      C \ ⋃ d : {d : Fin (F.cuts f).length // d.val < m}, F.path ⟨f,d.val⟩ '' I := by
  intro C
  let e := F.chart f
  let L := F.cuts f
  let A := {d : Fin L.length // d.val < m}
  let G (d : A) := segment ℝ (L[d.val.val]).1 (L[d.val.val]).2
  have hPlanar : planarCrosscutDomain (e '' C) (L.take m) = (e '' C) \ ⋃ d, G d := by
    ext z
    rw [mem_planarCrosscutDomain_iff, mem_sdiff]
    constructor
    · rintro ⟨hz,hAvoid⟩
      refine ⟨hz,fun hw ↦ ?_⟩
      obtain ⟨d,hd⟩ := mem_iUnion.mp hw
      exact hAvoid L[d.val.val]
        (List.mem_take_iff_getElem.mpr ⟨d.val.val,lt_min d.property d.val.isLt,rfl⟩) hd
    · rintro ⟨hz,hAvoid⟩
      refine ⟨hz,fun t ht hzt ↦ hAvoid ?_⟩
      obtain ⟨i,hi,hEq⟩ := List.mem_take_iff_getElem.mp ht
      refine mem_iUnion.mpr ⟨⟨⟨i,(lt_min_iff.mp hi).2⟩,(lt_min_iff.mp hi).1⟩,?_⟩
      change z ∈ segment ℝ L[i].1 L[i].2
      rwa [hEq]
  have hSrc : C ⊆ e.source := subset_closure.trans (F.closure_source f)
  have hLeft : e.symm '' (e '' C) = C := by
    rw [image_image]
    exact (show EqOn (e.symm ∘ e) id C from fun x hx ↦ e.left_inv (hSrc hx)).image_eq.trans
      (image_id C)
  have hST : e '' C ∪ (⋃ d, G d) ⊆ e.target := by
    apply union_subset
    · rintro _ ⟨x,hx,rfl⟩
      exact e.map_source (hSrc hx)
    · exact iUnion_subset fun d ↦ F.segment_target f d.val
  have hTransport : e.symm '' ((e '' C) \ ⋃ d, G d) =
      (e.symm '' (e '' C)) \ (⋃ d, e.symm '' G d) := by
    rw [← image_iUnion]
    have h := (e.symm.injOn.mono hST).image_sdiff_subset (t := ⋃ d, G d) subset_union_right
    rw [union_sdiff_right] at h
    have hFirst : e.symm '' (e '' C ∪ ⋃ d, G d) =
        (e.symm '' (e '' C)) ∪ (e.symm '' (⋃ d, G d)) := image_union _ _ _
    rw [hFirst,union_sdiff_right] at h
    exact h
  rw [hPlanar,hTransport,hLeft]
  congr 1
  exact iUnion_congr fun d ↦ (F.image_closed_path ⟨f,d.val⟩).symm

/-- An endpoint in an actual slit family is on the original frontier
or on a strictly earlier slit in that same original face. In particular,
the only attachment points needing curved-edge endpoint analysis are
on the original graph when it contains the frontier of the open region. -/
public theorem endpoint_on_frontier_or_earlier_path (F : MaterialFaceSlitFamily U)
    (hU : IsOpen U) (d : F.Cut) (b : Bool) :
    let x := F.path d (if b then 1 else 0)
    x ∈ frontier U ∨ ∃ j : Fin (F.cuts d.1).length, j < d.2 ∧ x ∈ F.path ⟨d.1,j⟩ '' I := by
  intro x
  let f := d.1
  let k := d.2
  let L := F.cuts f
  let C := connectedComponentIn U (F.representative f).val
  let P := F.chart f '' C
  let t : ℝ := if b then 1 else 0
  let z : ℂ := if b then (L[k.val]).2 else (L[k.val]).1
  have ht : t ∈ I := by cases b <;> simp [t]
  have hCoord : lineMap (L[k.val]).1 (L[k.val]).2 t = z := by
    cases b <;> simp [t,z,lineMap_apply_zero,lineMap_apply_one]
  have hx : x = (F.chart f).symm z := congrArg (F.chart f).symm hCoord
  have hzSeg : z ∈ segment ℝ (L[k.val]).1 (L[k.val]).2 :=
    hCoord ▸ lineMap_mem_segment ℝ _ _ ht
  have hxClosure : x ∈ closure C := F.closed_path_subset_face_closure d ⟨t,ht,rfl⟩
  by_cases hxU : x ∈ U
  · have hxC : x ∈ C := closure_connectedComponentIn_inter_subset ⟨hxClosure,hxU⟩
    have hzP : z ∈ P := ⟨x,hxC, by rw [hx,(F.chart f).right_inv (F.segment_target f k hzSeg)]⟩
    have hChain : ProperPlanarCrosscutChain P (L.take k.val ++ L[k.val] :: L.drop (k.val+1)) :=
      list_eq_take_get_drop L k ▸ F.chain f
    have hStep := hChain.at_step
    have hzBad : z ∉ planarCrosscutDomain P (L.take k.val) := by
      have hZ : z ∈ ({(L[k.val]).1,(L[k.val]).2} : Set ℂ) := by cases b <;> simp [z]
      have hzPair := hStep.meets_complement.symm ▸ hZ
      exact hzPair.2
    have hHit : ∃ e ∈ L.take k.val, z ∈ segment ℝ e.1 e.2 := by
      by_contra hh
      push Not at hh
      exact hzBad (mem_planarCrosscutDomain_iff.mpr ⟨hzP,hh⟩)
    obtain ⟨e,he,hz⟩ := hHit
    obtain ⟨j,hj,hEq⟩ := List.mem_take_iff_getElem.mp he
    let j' : Fin L.length := ⟨j,(lt_min_iff.mp hj).2⟩
    refine Or.inr ⟨j',(lt_min_iff.mp hj).1,?_⟩
    rw [F.image_closed_path]
    exact ⟨z,hEq ▸ hz,hx.symm⟩
  · exact Or.inl ((hU.frontier_eq).symm ▸
      ⟨closure_mono (connectedComponentIn_subset U _) hxClosure,hxU⟩)

end MaterialFaceSlitFamily

namespace RegularBallCoordinateArrangement

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}

/-- Collect the actual crosscuts of all the finitely many faces of
one regular ball arrangement. This retains a chart containing each
closed slit and the entire original face closure, and the actual atlas index used for
each cut chain. -/
public theorem exists_material_slit_family_with_chart_index (D : RegularBallCoordinateArrangement S y r)
    (hr : 0 ≤ r) :
    let U := S.position ⁻¹' Metric.ball y r \ D.graph
    Finite (ConnectedComponents ↥U) ∧
      ∃ (F : MaterialFaceSlitFamily U) (idx : ConnectedComponents ↥U → Fin D.n),
        (∀ f, F.chart f = materialComplexChart (S.charts (D.chartIndex (idx f)))) ∧
        ∀ f, PlanarCrosscutChainMinimizing
          (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f) := by
  intro U
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  let rep : ConnectedComponents ↥U → U := surjInv ConnectedComponents.surjective_coe
  have hRep : RightInverse rep ConnectedComponents.mk := rightInverse_surjInv _
  let E (i : Fin D.n) := materialComplexChart (S.charts (D.chartIndex i))
  have hChoose (f : ConnectedComponents ↥U) :
      let C := connectedComponentIn U (rep f).val
      ∃ (i : Fin D.n) (cuts : List (ℂ × ℂ)),
        closure C ⊆ (E i).source ∧
        ProperPlanarCrosscutChain (E i '' C) cuts ∧
        IsConnected (planarCrosscutDomain (E i '' C) cuts)ᶜ ∧
        PlanarCrosscutChainMinimizing (E i '' C) cuts ∧
        ∀ j : Fin cuts.length,
          segment ℝ ((cuts[j.val]).1) ((cuts[j.val]).2) ⊆ (E i).target ∧
          (E i).symm '' openSegment ℝ ((cuts[j.val]).1) ((cuts[j.val]).2) ⊆ C ∧
          IsClosedEmbedding (fun t : I ↦ (E i).symm (lineMap ((cuts[j.val]).1) ((cuts[j.val]).2) t.val)) := by
    intro C
    obtain ⟨n,P,hPieces,hCover⟩ := D.exists_finite_frontier_pieces hr (rep f).val
    obtain ⟨i,cuts,hSrc,_,hChain,hComp,hMin,_,hArcs⟩ :=
      exists_coordinate_face_minimizing_crosscut_chain_with_chart_range E D.center D.radius D.target
        (Metric.isOpen_ball.preimage S.proper.continuous) D.isClosed_graph
        ((preimage_mono Metric.ball_subset_closedBall).trans D.cover)
        D.frontier_disk_subset_graph (rep f).property P
        (fun j ↦ (hPieces j).1) (fun j ↦ (hPieces j).2) hCover.subset
    refine ⟨i,cuts,hSrc,hChain,hComp,hMin,?_⟩
    intro j
    obtain ⟨hT,hP,_,hEmb,_⟩ := hArcs (cuts.take j.val) (cuts.drop (j.val+1))
      (cuts[j.val]).1 (cuts[j.val]).2 (MaterialFaceSlitFamily.list_eq_take_get_drop cuts j)
    exact ⟨hT,hP,hEmb⟩
  choose i cuts hSrc hChain hComp hMin hArcs using hChoose
  let F : MaterialFaceSlitFamily U :=
    ⟨rep,hRep,E ∘ i,cuts,hSrc,hChain,hComp,fun f j ↦ (hArcs f j).1,
      fun f j ↦ (hArcs f j).2.1,fun f j ↦ (hArcs f j).2.2⟩
  exact ⟨D.finite_material_faces hr,F,i,fun _ ↦ rfl,hMin⟩


/-- Collect the actual crosscuts of all the finitely many faces of
one regular ball arrangement. This retains a chart containing each
closed slit and the entire original face closure. -/
public theorem exists_material_slit_family (D : RegularBallCoordinateArrangement S y r)
    (hr : 0 ≤ r) :
    let U := S.position ⁻¹' Metric.ball y r \ D.graph
    Finite (ConnectedComponents ↥U) ∧ ∃ F : MaterialFaceSlitFamily U,
      ∀ f, PlanarCrosscutChainMinimizing
        (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f) := by
  intro U
  obtain ⟨hFin,F,_,_,hMin⟩ := D.exists_material_slit_family_with_chart_index hr
  exact ⟨hFin,F,hMin⟩


omit [T2Space M] [FiniteDimensional ℝ E] in
/-- The frontier of the open material arrangement is part of the same
physical graph, including the original fixed sphere. -/
public theorem frontier_open_faces_subset_graph (D : RegularBallCoordinateArrangement S y r)
    (hr : 0 ≤ r) :
    frontier (S.position ⁻¹' Metric.ball y r \ D.graph) ⊆ D.graph := by
  let U := S.position ⁻¹' Metric.ball y r \ D.graph
  have hU : IsOpen U := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  intro x hx
  have hxC : x ∈ S.position ⁻¹' Metric.closedBall y r := by
    refine closure_minimal (s := U) ?_ (Metric.isClosed_closedBall.preimage S.proper.continuous) hx.1
    exact sdiff_subset.trans (preimage_mono Metric.ball_subset_closedBall)
  by_contra hG
  have hNot : x ∉ S.position ⁻¹' Metric.ball y r := fun hxB ↦
    hx.2 (hU.interior_eq.symm ▸ ⟨hxB,hG⟩)
  have hSphere : x ∈ S.position ⁻¹' Metric.sphere y r :=
    le_antisymm hxC (not_lt.mp hNot)
  exact hG (D.graph_eq_boundary_union_circles hr ▸ Or.inl hSphere)

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- On a fixed regular material ball, the endpoint either belongs to the
original graph or lies on an earlier slit in the same selected face. -/
public theorem slit_endpoint_on_graph_or_earlier_path (D : RegularBallCoordinateArrangement S y r)
    (hr : 0 ≤ r) (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
    (d : F.Cut) (b : Bool) :
    let x := F.path d (if b then 1 else 0)
    x ∈ D.graph ∨ ∃ j : Fin (F.cuts d.1).length, j < d.2 ∧ x ∈ F.path ⟨d.1,j⟩ '' I := by
  intro x
  exact (F.endpoint_on_frontier_or_earlier_path
    ((Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph) d b).imp
    (fun h ↦ D.frontier_open_faces_subset_graph hr h) id

end RegularBallCoordinateArrangement

end LeanGeometry.Ilmanen1995
