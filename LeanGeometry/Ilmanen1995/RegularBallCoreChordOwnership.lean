module

public import LeanGeometry.Ilmanen1995.RegularBallNativeCorePhysicalMarks
import all LeanGeometry.Ilmanen1995.PolygonAnnulusTopEdgeFan

/-! # The common inner panel chords form the actual marked polygon boundary -/

namespace LeanGeometry.Ilmanen1995.RegularBallSharedChordData

open AffineMap Function Geometry Set Topology Schoenflies
open scoped unitInterval

local notation "Q" => Schoenflies.Plane

variable {M E : Type*} [TopologicalSpace M] {U : Set M} {F : MaterialFaceSlitFamily U}
  {k : ℕ} {path : E → I → M} (d : RegularBallSharedChordData F k path)
  (f : ConnectedComponents ↥U)

/-- A panel child is labelled by its native polygon chord and by the
position between two successive common inner nodes on that chord. -/
public abbrev CommonInnerChild :=
  Σ e : Fin (d.length f) × Fin k, Fin (d.nodes.count (physicalRefinedEdge (d.dart f e.1) e.2))

/-- The literal native polygon chord carrying the visit pair. -/
@[expose] public noncomputable def innerChord (e : Fin (d.length f) × Fin k) : ℝ →ᵃ[ℝ] Q :=
  let C := d.C f
  let i := nativeChordIndex C.track.size e.1 e.2
  lineMap (C.track.mesh.polygon.vertex i) (C.track.mesh.polygon.vertex (i+1))

/-- Ordered affine fraction of each synchronized inner node. -/
@[expose] public noncomputable def innerNode (e : Fin (d.length f) × Fin k)
    (j : Fin (d.nodes.count (physicalRefinedEdge (d.dart f e.1) e.2)+1)) : ℝ :=
  (d.nodes.inner ⟨f,e⟩ j).val

public theorem innerNode_strictMono (e : Fin (d.length f) × Fin k) :
    StrictMono (d.innerNode f e) := d.nodes.inner_increasing ⟨f,e⟩

/-- Starting point of a child in the actual native polygon plane. -/
@[expose] public noncomputable def innerChildStart (e : d.CommonInnerChild f) : Q :=
  d.innerChord f e.1 (d.innerNode f e.1 e.2.castSucc)

/-- Terminal point of a child in the actual native polygon plane. -/
@[expose] public noncomputable def innerChildFinish (e : d.CommonInnerChild f) : Q :=
  d.innerChord f e.1 (d.innerNode f e.1 e.2.succ)

private theorem innerChord_injective (e : Fin (d.length f) × Fin k) :
    Injective (d.innerChord f e) :=
  lineMap_injective ℝ ((d.C f).track.mesh.polygon.vertex_ne_succ _)

private theorem chordIndex_injective :
    Injective (fun e : Fin (d.length f) × Fin k ↦ nativeChordIndex (d.C f).track.size e.1 e.2) :=
  (ZMod.finEquiv _).injective.comp ((Fin.castOrderIso (d.C f).track.size.symm).injective.comp finProdFinEquiv.injective)

private theorem innerChord_mem_edge (e : Fin (d.length f) × Fin k) {t : ℝ} (ht : t ∈ Icc 0 1) :
    d.innerChord f e t ∈ (d.C f).track.mesh.polygon.edge (nativeChordIndex (d.C f).track.size e.1 e.2) :=
  lineMap_mem_segment ℝ _ _ ht

/-- A point strictly inside one native chord cannot be on another native
polygon chord. This includes the cyclic end of the polygon. -/
public theorem innerChord_open_eq_only_same
    {e e' : Fin (d.length f) × Fin k} {s t : ℝ} (hs : s ∈ Ioo 0 1) (ht : t ∈ Icc 0 1)
    (he : d.innerChord f e s = d.innerChord f e' t) : e = e' := by
  by_contra! hne
  let C := d.C f
  let P := C.track.mesh.polygon
  let i := nativeChordIndex C.track.size e.1 e.2
  let i' := nativeChordIndex C.track.size e'.1 e'.2
  have hi : i ≠ i' := (chordIndex_injective d f).ne hne
  have hz := P.edges_meet i i' hi
    ⟨d.innerChord_mem_edge f e (Ioo_subset_Icc_self hs),he.symm ▸ d.innerChord_mem_edge f e' ht⟩
  have h₀ : d.innerChord f e (0 : ℝ) = P.vertex i := lineMap_apply_zero _ _
  have h₁ : d.innerChord f e (1 : ℝ) = P.vertex (i+1) := lineMap_apply_one _ _
  rcases mem_insert_iff.mp hz with h | h
  · exact hs.1.ne' (d.innerChord_injective f e (h.trans h₀.symm))
  · exact hs.2.ne (d.innerChord_injective f e ((mem_singleton_iff.mp h).trans h₁.symm))

public theorem innerChild_distinct (e : d.CommonInnerChild f) :
    d.innerChildStart f e ≠ d.innerChildFinish f e :=
  (d.innerChord_injective f e.1).ne ((d.innerNode_strictMono f e.1 Fin.castSucc_lt_succ).ne)

public theorem innerChild_endpoints_marked (e : d.CommonInnerChild f) :
    d.innerChildStart f e ∈ d.nativeCorePhysicalMarks f ∧
    d.innerChildFinish f e ∈ d.nativeCorePhysicalMarks f :=
  ⟨mem_iUnion.mpr ⟨e.1,mem_range_self e.2.castSucc⟩,
    mem_iUnion.mpr ⟨e.1,mem_range_self e.2.succ⟩⟩

private theorem innerChild_open (e : d.CommonInnerChild f) :
    openSegment ℝ (d.innerChildStart f e) (d.innerChildFinish f e) =
      d.innerChord f e.1 '' Ioo (d.innerNode f e.1 e.2.castSucc) (d.innerNode f e.1 e.2.succ) := by
  change openSegment ℝ ((d.innerChord f e.1) _) ((d.innerChord f e.1) _) = _
  rw [← image_openSegment ℝ,openSegment_eq_Ioo (d.innerNode_strictMono f e.1 Fin.castSucc_lt_succ)]

/-- No marked point occurs in the strict interior of an actual common
child. Points contributed by other original chords can only be
polygon endpoints, so collecting marks across the whole face does not
create any extra subdivision inside the child. -/
public theorem innerChild_open_disjoint_marks (e : d.CommonInnerChild f) :
    Disjoint (openSegment ℝ (d.innerChildStart f e) (d.innerChildFinish f e))
      (d.nativeCorePhysicalMarks f) := by
  change Disjoint _ (⋃ u : Fin (d.length f) × Fin k, range (d.innerChord f u ∘ d.innerNode f u))
  refine disjoint_left.mpr ?_
  intro x hx hm
  obtain ⟨s,hs,rfl⟩ := d.innerChild_open f e ▸ hx
  obtain ⟨u,⟨j,hj⟩⟩ := mem_iUnion.mp hm
  have hsI : s ∈ Ioo (0 : ℝ) 1 :=
    ⟨(d.nodes.inner ⟨f,e.1⟩ e.2.castSucc).property.1.trans_lt hs.1,
      hs.2.trans_le (d.nodes.inner ⟨f,e.1⟩ e.2.succ).property.2⟩
  have he : e.1 = u := d.innerChord_open_eq_only_same f hsI
    (d.nodes.inner ⟨f,u⟩ j).property hj.symm
  subst u
  have hS : d.innerNode f e.1 j = s := d.innerChord_injective f e.1 hj
  exact disjoint_left.mp (orderedNodes_disjoint_openChild (d.innerNode_strictMono f e.1) e.2)
    ⟨j,hS⟩ hs

/-- Different actual children have disjoint open chords. -/
public theorem pairwise_innerChild_open_disjoint :
    Pairwise (Disjoint on fun e : d.CommonInnerChild f ↦
      openSegment ℝ (d.innerChildStart f e) (d.innerChildFinish f e)) := by
  intro e e' hne
  refine disjoint_left.mpr ?_
  intro x hx hx'
  change x ∈ openSegment ℝ (d.innerChildStart f e) (d.innerChildFinish f e) at hx
  change x ∈ openSegment ℝ (d.innerChildStart f e') (d.innerChildFinish f e') at hx'
  obtain ⟨s,hs,rfl⟩ := d.innerChild_open f e ▸ hx
  obtain ⟨t,ht,h⟩ := d.innerChild_open f e' ▸ hx'
  have hI (e : d.CommonInnerChild f) {r : ℝ}
      (h : r ∈ Ioo (d.innerNode f e.1 e.2.castSucc) (d.innerNode f e.1 e.2.succ)) :
      r ∈ Ioo (0 : ℝ) 1 :=
    ⟨(d.nodes.inner ⟨f,e.1⟩ e.2.castSucc).property.1.trans_lt h.1,
      h.2.trans_le (d.nodes.inner ⟨f,e.1⟩ e.2.succ).property.2⟩
  have he := d.innerChord_open_eq_only_same f (hI e hs) (Ioo_subset_Icc_self (hI e' ht)) h.symm
  rcases e with ⟨e,j⟩
  rcases e' with ⟨e',j'⟩
  change e = e' at he
  subst e'
  have ht' : t = s := d.innerChord_injective f e h
  subst t
  have hne' : j ≠ j' := fun he ↦ hne (congrArg (Sigma.mk e) he)
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · have hle := (d.innerNode_strictMono f e).monotone (show j.succ ≤ j'.castSucc from Nat.succ_le_of_lt hlt)
    exact (hs.2.trans_le hle).not_ge ht.1.le
  · have hle := (d.innerNode_strictMono f e).monotone (show j'.succ ≤ j.castSucc from Nat.succ_le_of_lt hlt)
    exact (ht.2.trans_le hle).not_ge hs.1.le

/-- The actual synchronized children cover the true native boundary. -/
public theorem innerChild_cover_frontier :
    (⋃ e : d.CommonInnerChild f, segment ℝ (d.innerChildStart f e) (d.innerChildFinish f e)) =
      frontier (d.C f).K.space := by
  let C := d.C f
  let P := C.track.mesh.polygon
  let ix := fun e : Fin (d.length f) × Fin k ↦ nativeChordIndex C.track.size e.1 e.2
  have hSurj : Surjective ix :=
    (ZMod.finEquiv _).surjective.comp ((Fin.castOrderIso C.track.size.symm).surjective.comp finProdFinEquiv.surjective)
  have hSeg (e : d.CommonInnerChild f) :
      segment ℝ (d.innerChildStart f e) (d.innerChildFinish f e) =
        d.innerChord f e.1 '' Icc (d.innerNode f e.1 e.2.castSucc) (d.innerNode f e.1 e.2.succ) := by
    change segment ℝ ((d.innerChord f e.1) _) ((d.innerChord f e.1) _) = _
    rw [← image_segment ℝ,segment_eq_Icc ((d.innerNode_strictMono f e.1).monotone
      (Fin.castSucc_le_succ e.2))]
  apply subset_antisymm
  · intro x hx
    obtain ⟨e,he⟩ := mem_iUnion.mp hx
    obtain ⟨t,ht,rfl⟩ := hSeg e ▸ he
    have htI : t ∈ Icc (0 : ℝ) 1 :=
      ⟨(d.nodes.inner ⟨f,e.1⟩ e.2.castSucc).property.1.trans ht.1,
        ht.2.trans (d.nodes.inner ⟨f,e.1⟩ e.2.succ).property.2⟩
    exact C.frontier.symm ▸ subset_iUnion P.edge (ix e.1) (d.innerChord_mem_edge f e.1 htI)
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (C.frontier ▸ hx)
    obtain ⟨e,rfl⟩ := hSurj i
    obtain ⟨t,ht,rfl⟩ := (segment_eq_image_lineMap ℝ (P.vertex (ix e)) (P.vertex (ix e+1))).subset hi
    have hEnd := d.nodes.inner_endpoints ⟨f,e⟩
    have h0 : d.innerNode f e 0 = 0 := congrArg Subtype.val hEnd.1
    have h1 : d.innerNode f e (Fin.last _) = 1 := congrArg Subtype.val hEnd.2
    obtain ⟨j,hj⟩ := cover_cells (d.nodes.pos _) (d.innerNode_strictMono f e)
      (by simpa only [h0,h1] using ht)
    exact mem_iUnion.mpr ⟨⟨e,j⟩,(hSeg ⟨e,j⟩).symm ▸ mem_image_of_mem _ hj⟩

end LeanGeometry.Ilmanen1995.RegularBallSharedChordData
