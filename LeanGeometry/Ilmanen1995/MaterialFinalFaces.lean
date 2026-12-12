module

public import LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily
public import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.GDelta.Basic

/-! # Actual material components after removing the full slit family -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Set Topology

local notation "I" => Icc (0 : ℝ) 1

namespace MaterialFaceSlitFamily

variable {M : Type*} [TopologicalSpace M] {U : Set M}
  (F : MaterialFaceSlitFamily U)

/-- The common open region after removing all closed physical slits. -/
@[expose] public noncomputable def finalRegion : Set M := U \ ⋃ d : F.Cut, F.path d '' I

/-- The open part of a given original material face after all the cuts. -/
@[expose] public noncomputable def finalFace (f : ConnectedComponents ↥U) : Set M :=
  connectedComponentIn U (F.representative f).val \
    ⋃ j : Fin (F.cuts f).length, F.path ⟨f,j⟩ '' I

/-- Away from the original graph, the closure of a slit can meet only
its own original face. A shared endpoint on the excluded graph is allowed. -/
public theorem slit_inter_original_face (d : F.Cut) :
    (F.path d '' I) ∩ U ⊆ connectedComponentIn U (F.representative d.1).val :=
  fun _ hx ↦ closure_connectedComponentIn_inter_subset
    ⟨F.closed_path_subset_face_closure d hx.1,hx.2⟩

private theorem original_label {f : ConnectedComponents ↥U} {x : M}
    (hx : x ∈ connectedComponentIn U (F.representative f).val) :
    ConnectedComponents.mk
      (⟨x,connectedComponentIn_subset _ _ hx⟩ : U) = f := by
  rw [connectedComponentIn_eq_image (F.representative f).property] at hx
  obtain ⟨x',hx',rfl⟩ := hx
  exact (ConnectedComponents.coe_eq_coe'.2 hx').trans (F.represents f)

/-- Local slit removal agrees with global removal on the actual original face,
including when slits in different faces share a point on the original graph. -/
public theorem finalFace_eq_inter_finalRegion (f : ConnectedComponents ↥U) :
    F.finalFace f = connectedComponentIn U (F.representative f).val ∩ F.finalRegion := by
  ext x
  constructor
  · rintro ⟨hx,hAvoid⟩
    refine ⟨hx,connectedComponentIn_subset _ _ hx,?_⟩
    intro hHit
    obtain ⟨d,hd⟩ := mem_iUnion.mp hHit
    have hEq : d.1 = f := (F.original_label (F.slit_inter_original_face d
      ⟨hd,connectedComponentIn_subset _ _ hx⟩)).symm.trans (F.original_label hx)
    rcases d with ⟨g,j⟩
    change g = f at hEq
    subst g
    exact hAvoid (mem_iUnion.mpr ⟨j,hd⟩)
  · rintro ⟨hx,hRegion⟩
    refine ⟨hx,?_⟩
    intro hh
    obtain ⟨j,hj⟩ := mem_iUnion.mp hh
    exact hRegion.2 (mem_iUnion.mpr ⟨⟨f,j⟩,hj⟩)

public theorem finalFace_subset_finalRegion (f : ConnectedComponents ↥U) :
    F.finalFace f ⊆ F.finalRegion := by
  rw [F.finalFace_eq_inter_finalRegion]
  exact inter_subset_right

private theorem isConnected_planarCrosscutDomain {P : Set ℂ} {L : List (ℂ × ℂ)}
    (h : ProperPlanarCrosscutChain P L) : IsConnected (planarCrosscutDomain P L) := by
  induction h with
  | nil hConn => exact hConn
  | cons _ _ _ ih => exact ih

/-- The open remainder of each original face is still connected.
This uses connectedness of the actual successive merging crosscuts. -/
public theorem isConnected_finalFace (f : ConnectedComponents ↥U) : IsConnected (F.finalFace f) := by
  let C := connectedComponentIn U (F.representative f).val
  let e := F.chart f
  let L := F.cuts f
  let P := planarCrosscutDomain (e '' C) L
  have hTransport : e.symm '' P = F.finalFace f := by
    have h := F.image_planarCutPrefix_eq_material_sdiff f L.length
    have hList : (F.cuts f).take L.length = L := List.take_length
    rw [hList] at h
    change e.symm '' P = C \ ⋃ j : {j : Fin L.length // j.val < L.length}, F.path ⟨f,j.val⟩ '' I at h
    rw [h]
    congr 1
    ext x
    simp only [mem_iUnion, Subtype.exists, exists_prop]
    exact ⟨fun ⟨j,_,hj⟩ ↦ ⟨j,hj⟩, fun ⟨j,hj⟩ ↦ ⟨j,j.isLt,hj⟩⟩
  have hP : IsConnected P := isConnected_planarCrosscutDomain (F.chain f)
  have hT : P ⊆ e.target := by
    intro z hz
    obtain ⟨x,hx,hEq⟩ := (planarCrosscutDomain_subset_avoiding (e '' C) L).1 hz
    exact hEq ▸ e.map_source (F.closure_source f (subset_closure hx))
  rw [← hTransport]
  exact hP.image e.symm (e.symm.continuousOn.mono hT)

private theorem original_component_of_mem {x : M} (hx : x ∈ U) :
    connectedComponentIn U x =
      connectedComponentIn U (F.representative (ConnectedComponents.mk ⟨x,hx⟩)).val := by
  let a : U := ⟨x,hx⟩
  have hRep := F.represents (ConnectedComponents.mk a)
  have hMem : F.representative (ConnectedComponents.mk a) ∈ connectedComponent a :=
    ConnectedComponents.coe_eq_coe'.mp hRep
  exact connectedComponentIn_eq ((connectedComponentIn_eq_image hx).symm ▸
    ⟨_,hMem,rfl⟩)

/-- The component containing a point of the final graph complement is exactly
the final remainder of its original component. -/
public theorem connectedComponentIn_finalRegion {x : M} (hx : x ∈ F.finalRegion) :
    connectedComponentIn F.finalRegion x = F.finalFace (ConnectedComponents.mk ⟨x,hx.1⟩) := by
  let f := ConnectedComponents.mk (⟨x,hx.1⟩ : U)
  have hOriginal := F.original_component_of_mem hx.1
  apply subset_antisymm
  · rw [F.finalFace_eq_inter_finalRegion]
    exact subset_inter (hOriginal ▸ isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx) ((connectedComponentIn_subset F.finalRegion x).trans sdiff_subset))
      (connectedComponentIn_subset _ _)
  · apply (F.isConnected_finalFace f).isPreconnected.subset_connectedComponentIn
    · rw [F.finalFace_eq_inter_finalRegion, ← hOriginal]
      exact ⟨mem_connectedComponentIn hx.1,hx⟩
    · exact F.finalFace_subset_finalRegion f

/-- Membership in a final material face identifies the component label
of the same physical point before removal of the slits. -/
public theorem label_eq_of_mem_finalFace (f : ConnectedComponents ↥U) {x : M}
    (hx : x ∈ F.finalFace f) :
    ConnectedComponents.mk (⟨x,(F.finalFace_subset_finalRegion f hx).1⟩ : U) = f :=
  F.original_label hx.1

/-- The inclusion into the original open material region induces a bijection
of components. In particular, different local sides of a single cut in an
original face still belong to the same final component. -/
public theorem final_components_bijective :
    let inc : ↥F.finalRegion → ↥U := fun x ↦ ⟨x.val,x.property.1⟩
    let hc : Continuous inc := continuous_subtype_val.subtype_mk _
    Bijective hc.connectedComponentsMap := by
  intro inc hc
  constructor
  · intro a b hab
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe b
    have hLabel : ConnectedComponents.mk (inc x) = ConnectedComponents.mk (inc y) := hab
    apply ConnectedComponents.coe_eq_coe'.2
    have hMem : x.val ∈ F.finalFace (ConnectedComponents.mk (inc y)) := by
      rw [← hLabel, ← F.connectedComponentIn_finalRegion x.property]
      exact mem_connectedComponentIn x.property
    rw [← F.connectedComponentIn_finalRegion y.property,
      connectedComponentIn_eq_image y.property] at hMem
    obtain ⟨z,hz,hEq⟩ := hMem
    exact (show z = x from Subtype.ext hEq) ▸ hz
  · intro f
    obtain ⟨x,hx⟩ := (F.isConnected_finalFace f).nonempty
    refine ⟨ConnectedComponents.mk (⟨x,F.finalFace_subset_finalRegion f hx⟩ : F.finalRegion),?_⟩
    exact F.original_label hx.1

/-- Each closed material slit is closed as a subset of the material space. -/
public theorem isClosed_closed_path (d : F.Cut) : IsClosed (F.path d '' I) := by
  have hEq : F.path d '' I = range (fun t : I ↦ F.path d t.val) := by
    ext x
    exact ⟨fun ⟨t,ht,hx⟩ ↦ ⟨⟨t,ht⟩,hx⟩,fun ⟨t,hx⟩ ↦ ⟨t.val,t.property,hx⟩⟩
  rw [hEq]
  exact (F.embedding d.1 d.2).isClosed_range

/-- Removing the full finite family leaves an open material region. -/
public theorem isOpen_finalRegion [Finite (ConnectedComponents ↥U)] (hU : IsOpen U) :
    IsOpen F.finalRegion := by
  apply hU.sdiff
  apply isClosed_iUnion_of_finite
  intro d
  exact F.isClosed_closed_path d

private theorem interior_segment_complex (a b : ℂ) :
    interior (segment ℝ a b) = ∅ := by
  by_contra h
  have hSpan : affineSpan ℝ (segment ℝ a b) = ⊤ :=
    (convex_segment a b).interior_nonempty_iff_affineSpan_eq_top.mp (nonempty_iff_ne_empty.mpr h)
  have hDir : (ℝ ∙ (b - a) : Submodule ℝ ℂ) = ⊤ := by
    simpa only [direction_affineSpan, vectorSpan_segment, vsub_eq_sub, AffineSubspace.direction_top]
      using congrArg AffineSubspace.direction hSpan
  by_cases hba : b = a
  · subst b
    have hRank := congrArg (fun W : Submodule ℝ ℂ ↦ Module.finrank ℝ W) hDir
    change Module.finrank ℝ (ℝ ∙ (a-a) : Submodule ℝ ℂ) = Module.finrank ℝ (⊤ : Submodule ℝ ℂ) at hRank
    rw [sub_self, Submodule.span_zero_singleton, finrank_bot, finrank_top, Complex.finrank_real_complex] at hRank
    exact (by decide : (0 : ℕ) ≠ 2) hRank
  · have hRank := congrArg (fun W : Submodule ℝ ℂ ↦ Module.finrank ℝ W) hDir
    change Module.finrank ℝ (ℝ ∙ (b-a)) = Module.finrank ℝ (⊤ : Submodule ℝ ℂ) at hRank
    rw [finrank_span_singleton (sub_ne_zero.mpr hba), finrank_top, Complex.finrank_real_complex] at hRank
    exact (by decide : (1 : ℕ) ≠ 2) hRank

private theorem isNowhereDense_closed_path (d : F.Cut) : IsNowhereDense (F.path d '' I) := by
  let e := F.chart d.1
  let L := F.cuts d.1
  let A := segment ℝ L[d.2.val].1 L[d.2.val].2
  have hT : A ⊆ e.target := F.segment_target d.1 d.2
  have hSeg : F.path d '' I = e.symm '' A := F.image_closed_path d
  have hClosed : IsClosed (F.path d '' I) := F.isClosed_closed_path d
  apply hClosed.isNowhereDense_iff.mpr
  by_contra hNon
  let O := interior (F.path d '' I)
  have hSrc : O ⊆ e.source := by
    intro x hx
    have hx' : x ∈ F.path d '' I := interior_subset hx
    rw [hSeg] at hx'
    obtain ⟨z,hz,hzx⟩ := hx'
    exact hzx ▸ e.map_target (hT hz)
  have hIn : e '' O ⊆ A := by
    rintro z ⟨x,hx,hxz⟩
    have hx' : x ∈ F.path d '' I := interior_subset hx
    rw [hSeg] at hx'
    obtain ⟨w,hw,hwx⟩ := hx'
    have hEq := e.right_inv (hT hw)
    rw [hwx,hxz] at hEq
    exact hEq.symm ▸ hw
  have hEmpty := interior_maximal hIn (e.isOpen_image_of_subset_source isOpen_interior hSrc)
  rcases nonempty_iff_ne_empty.mpr hNon with ⟨x,hx⟩
  have hZ := hEmpty (mem_image_of_mem e hx)
  rw [interior_segment_complex] at hZ
  exact hZ

/-- Within any open original face, the fully cut open face is dense: finite
closed line segments in the actual surface chart remove no open set. -/
public theorem closure_finalFace (f : ConnectedComponents ↥U)
    (hOpen : IsOpen (connectedComponentIn U (F.representative f).val)) :
    closure (F.finalFace f) = closure (connectedComponentIn U (F.representative f).val) := by
  let K := ⋃ j : Fin (F.cuts f).length, F.path ⟨f,j⟩ '' I
  have hK : IsClosed K := isClosed_iUnion_of_finite fun j ↦ F.isClosed_closed_path ⟨f,j⟩
  have hNowhere : IsNowhereDense K :=
    IsNowhereDense.iUnion fun j ↦ F.isNowhereDense_closed_path ⟨f,j⟩
  have hDense : Dense Kᶜ :=
    interior_eq_empty_iff_dense_compl.mp (hK.isNowhereDense_iff.mp hNowhere)
  apply subset_antisymm (closure_mono sdiff_subset)
  exact closure_minimal
    (by simpa only [finalFace, Set.sdiff_eq, K] using hDense.open_subset_closure_inter hOpen)
    isClosed_closure

/-- The material boundary of a final face consists exactly of its original
frontier and its own closed slit paths. Repeated visits to a point of this set
are tracked by the distinct banks of the local patch charts. -/
public theorem frontier_finalFace (f : ConnectedComponents ↥U)
    (hOpen : IsOpen (connectedComponentIn U (F.representative f).val)) :
    frontier (F.finalFace f) = frontier (connectedComponentIn U (F.representative f).val) ∪
      ⋃ j : Fin (F.cuts f).length, F.path ⟨f,j⟩ '' I := by
  have hClosed : IsClosed (⋃ j : Fin (F.cuts f).length, F.path ⟨f,j⟩ '' I) :=
    isClosed_iUnion_of_finite fun j ↦ F.isClosed_closed_path ⟨f,j⟩
  have hK : (⋃ j : Fin (F.cuts f).length, F.path ⟨f,j⟩ '' I) ⊆
      closure (connectedComponentIn U (F.representative f).val) :=
    iUnion_subset fun j ↦ F.closed_path_subset_face_closure ⟨f,j⟩
  have hFinalOpen : IsOpen (F.finalFace f) := hOpen.sdiff hClosed
  rw [hFinalOpen.frontier_eq, F.closure_finalFace f hOpen, hOpen.frontier_eq, finalFace]
  ext x
  simp only [mem_sdiff, mem_union, not_and_or, not_not]
  exact ⟨fun ⟨hx,h⟩ ↦ h.imp (And.intro hx) id,
    fun h ↦ h.elim (fun ⟨hx,hC⟩ ↦ ⟨hx,Or.inl hC⟩) (fun hKx ↦ ⟨hK hKx,Or.inr hKx⟩)⟩

/-- Open interiors of different original faces have disjoint closures
off the final graph. In fact the common open region has the same point
membership in a face as in its physical closure. -/
public theorem closure_finalFace_inter_finalRegion (f : ConnectedComponents ↥U)
    (hOpen : IsOpen (connectedComponentIn U (F.representative f).val)) :
    closure (F.finalFace f) ∩ F.finalRegion = F.finalFace f := by
  rw [F.closure_finalFace f hOpen, F.finalFace_eq_inter_finalRegion]
  exact subset_antisymm (fun _ h ↦
    ⟨closure_connectedComponentIn_inter_subset ⟨h.1,h.2.1⟩,h.2⟩)
    (inter_subset_inter_left _ subset_closure)

/-- Two different final faces can overlap in their physical closures only
outside the original open region. This does not preclude overlap on an
actual original edge or at an original graph vertex. -/
public theorem inter_closure_finalFace_subset_compl {f g : ConnectedComponents ↥U} (hfg : f ≠ g) :
    closure (F.finalFace f) ∩ closure (F.finalFace g) ⊆ Uᶜ := by
  intro x hx hU
  have hf := closure_connectedComponentIn_inter_subset
    ⟨closure_mono (show F.finalFace f ⊆ _ from sdiff_subset) hx.1,hU⟩
  have hg := closure_connectedComponentIn_inter_subset
    ⟨closure_mono (show F.finalFace g ⊆ _ from sdiff_subset) hx.2,hU⟩
  exact hfg ((F.original_label hf).symm.trans (F.original_label hg))

/-- Every slit point in the original open region lies in the open arc of
one unique slit. A later slit may reach it as an endpoint, but the first
slit carrying it cannot have reached it as an endpoint: such an endpoint
would already lie on an earlier cut. -/
public theorem existsUnique_open_path_of_mem_slitCarrier {x : M} (hU : IsOpen U)
    (hxU : x ∈ U) (hx : x ∈ ⋃ d : F.Cut, F.path d '' I) :
    ∃! d : F.Cut, x ∈ F.path d '' Ioo (0 : ℝ) 1 := by
  obtain ⟨d,hd⟩ := mem_iUnion.mp hx
  let f := d.1
  let P (j : ℕ) := ∃ hj : j < (F.cuts f).length, x ∈ F.path ⟨f,⟨j,hj⟩⟩ '' I
  have hSome : ∃ j, P j := ⟨d.2.val,d.2.isLt,hd⟩
  classical
  obtain ⟨hj,hjHit⟩ := Nat.find_spec hSome
  let k : Fin (F.cuts f).length := ⟨Nat.find hSome,hj⟩
  let e : F.Cut := ⟨f,k⟩
  obtain ⟨t,ht,htEq⟩ := hjHit
  have hNoEnd (s : Bool) (he : F.path e (if s then 1 else 0) = x) : False := by
    rcases F.endpoint_on_frontier_or_earlier_path hU e s with h | ⟨j,hjLt,hHit⟩
    · rw [he,hU.frontier_eq] at h
      exact h.2 hxU
    · rw [he] at hHit
      exact Nat.find_min hSome hjLt ⟨j.isLt,hHit⟩
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun ht0 ↦
    hNoEnd false (ht0 ▸ htEq)
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun ht1 ↦
    hNoEnd true (ht1 ▸ htEq)
  have hE : x ∈ F.path e '' Ioo (0 : ℝ) 1 := ⟨t,⟨ht0,ht1⟩,htEq⟩
  refine ⟨e,hE,?_⟩
  intro e' he'
  by_contra hn
  exact disjoint_left.mp (F.open_paths_pairwise_disjoint hn) he' hE

/-- The actual final faces exhaust the open graph complement. -/
public theorem iUnion_finalFace : (⋃ f, F.finalFace f) = F.finalRegion := by
  refine subset_antisymm (iUnion_subset F.finalFace_subset_finalRegion) ?_
  intro x hx
  exact mem_iUnion.mpr ⟨_,F.connectedComponentIn_finalRegion hx ▸ mem_connectedComponentIn hx⟩

private theorem iUnion_original_faces :
    (⋃ f, connectedComponentIn U (F.representative f).val) = U := by
  refine subset_antisymm (iUnion_subset fun f ↦ connectedComponentIn_subset _ _) ?_
  intro x hx
  exact mem_iUnion.mpr ⟨_,F.original_component_of_mem hx ▸ mem_connectedComponentIn hx⟩

/-- No point of the physical closure of the original region is lost by
cutting simultaneously in all material faces. -/
public theorem closure_finalRegion [Finite (ConnectedComponents ↥U)] [LocallyConnectedSpace M]
    (hU : IsOpen U) : closure F.finalRegion = closure U := by
  calc
    closure F.finalRegion = ⋃ f, closure (F.finalFace f) :=
      (congrArg closure F.iUnion_finalFace).symm.trans (closure_iUnion_of_finite _)
    _ = ⋃ f, closure (connectedComponentIn U (F.representative f).val) :=
      iUnion_congr fun f ↦ F.closure_finalFace f hU.connectedComponentIn
    _ = closure U := (closure_iUnion_of_finite _).symm.trans (congrArg closure F.iUnion_original_faces)

/-- The union of the physical frontiers of all final faces is exactly the
physical frontier of the final open region. This is an equality of sets;
individual boundary occurrences are additional data over this set. -/
public theorem iUnion_frontier_finalFace [Finite (ConnectedComponents ↥U)] [LocallyConnectedSpace M]
    (hU : IsOpen U) : (⋃ f, frontier (F.finalFace f)) = frontier F.finalRegion := by
  have hOpen (f : ConnectedComponents ↥U) : IsOpen (F.finalFace f) :=
    hU.connectedComponentIn.sdiff (isClosed_iUnion_of_finite fun j ↦ F.isClosed_closed_path ⟨f,j⟩)
  have hRegion := F.isOpen_finalRegion hU
  rw [hRegion.frontier_eq, ← F.iUnion_finalFace, closure_iUnion_of_finite]
  ext x
  simp only [mem_iUnion, mem_sdiff]
  constructor
  · rintro ⟨f,hf⟩
    rw [(hOpen f).frontier_eq] at hf
    refine ⟨⟨f,hf.1⟩,?_⟩
    intro ⟨g,hg⟩
    have hIn : x ∈ ⋃ j, F.finalFace j := mem_iUnion.mpr ⟨g,hg⟩
    rw [F.iUnion_finalFace] at hIn
    exact hf.2 ((F.closure_finalFace_inter_finalRegion f hU.connectedComponentIn) ▸
      (show x ∈ closure (F.finalFace f) ∩ F.finalRegion from ⟨hf.1,hIn⟩))
  · rintro ⟨⟨f,hf⟩,hNot⟩
    exact ⟨f,(hOpen f).frontier_eq ▸ ⟨hf,fun h ↦ hNot ⟨f,h⟩⟩⟩

end MaterialFaceSlitFamily

end LeanGeometry.Ilmanen1995
