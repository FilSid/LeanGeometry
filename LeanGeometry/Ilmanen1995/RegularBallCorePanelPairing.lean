module

public import LeanGeometry.Ilmanen1995.RegularBallCoreChordOwnership
public import LeanGeometry.Ilmanen1995.NativeFrontierChildMatching
public import LeanGeometry.Ilmanen1995.RegularBallNativeCoreFan

/-! # Actual panel children and the refined edges of the selected core -/

namespace LeanGeometry.Ilmanen1995.RegularBallSharedChordData

open AffineMap Function Geometry Set Topology
open scoped unitInterval

local notation "P" => ℝ × ℝ
local notation "Q" => Schoenflies.Plane

variable {M E : Type*} [TopologicalSpace M] {U : Set M} {F : MaterialFaceSlitFamily U}
  {k : ℕ} {path : E → I → M} (d : RegularBallSharedChordData F k path)
  (f : ConnectedComponents ↥U)

private theorem equal_native_edges_of_open_contact
    {J : SimplicialComplex ℝ P} {e g : MeshFrontierEdge J}
    {a b x : P} (hEnds : e.val = {a,b}) (hNe : a ≠ b)
    (hx : x ∈ openSegment ℝ a b) (hg : x ∈ convexHull ℝ (g.val : Set P)) : e = g := by
  have hClosed : x ∈ convexHull ℝ (e.val : Set P) := by
    rw [hEnds,Finset.coe_insert,Finset.coe_singleton,convexHull_pair]
    exact openSegment_subset_segment ℝ _ _ hx
  have hInter : x ∈ convexHull ℝ ((e.val ∩ g.val : Finset P) : Set P) := by
    rw [Finset.coe_inter,← J.convexHull_inter_convexHull e.property.1 g.property.1]
    exact ⟨hClosed,hg⟩
  have hNo (v : P) (hv : v ∈ e.val) : x ≠ v := by
    intro he
    obtain ⟨t,ht,htx⟩ := (openSegment_eq_image_lineMap ℝ a b).subset hx
    rw [hEnds] at hv
    rcases Finset.mem_insert.mp hv with hv | hv
    · have hE : lineMap a b t = lineMap a b (0 : ℝ) := by rw [htx,he,hv,lineMap_apply_zero]
      exact ht.1.ne' (lineMap_injective ℝ hNe hE)
    · have hv' : v = b := Finset.mem_singleton.mp hv
      have hE : lineMap a b t = lineMap a b (1 : ℝ) := by rw [htx,he,hv',lineMap_apply_one]
      exact ht.2.ne (lineMap_injective ℝ hNe hE)
  by_contra! h
  have hProper : e.val ∩ g.val ⊂ e.val := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,?_⟩
    intro he
    have hSub : e.val ⊆ g.val := he ▸ Finset.inter_subset_right
    exact h (Subtype.ext (Finset.eq_of_subset_of_card_le hSub (by rw [e.property.2.1,g.property.2.1])))
  have hSmall := Finset.card_lt_card hProper
  rw [e.property.2.1] at hSmall
  have hCase : (e.val ∩ g.val).card = 0 ∨ (e.val ∩ g.val).card = 1 := by omega
  rcases hCase with hz | hz
  · rw [Finset.card_eq_zero.mp hz,Finset.coe_empty,convexHull_empty] at hInter
    exact hInter
  · obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hz
    have hw' : w ∈ e.val := Finset.inter_subset_left (hw.symm ▸ Finset.mem_singleton_self _)
    rw [hw,Finset.coe_singleton,convexHull_singleton] at hInter
    exact hNo w hw' hInter

set_option maxHeartbeats 1200000 in
/-- With the exact same selected core and sorted physical marks, its
refined frontier edges are in one-to-one correspondence with the
actual material annulus panels. The readout is the entire affine side
map and its exact orientation, rather than merely endpoint incidence. -/
public theorem exists_corePanelChildEquiv
    {J : SimplicialComplex ℝ P} (hJ : J = transportMeshToCartesian coreCartesian (d.C f).K)
    {side : PlanarMeshFace J × Fin 3 ≃ (MeshInteriorEdge J × Fin 2) ⊕ MeshFrontierEdge J}
    {a b : MeshFrontierEdge J → P} (hEnds : ∀ e, e.val = {a e,b e})
    (B : NativeCoreMarkedSubdivision J side a b (coreCartesian '' d.nativeCorePhysicalMarks f)) :
    ∃ φ : d.CommonInnerChild f ≃ (Σ e : MeshFrontierEdge J, Fin (B.count (.inr e))),
      ∃ reverse : d.CommonInnerChild f → Bool, ∀ c (t : ℝ),
        coreCartesian (lineMap (d.innerChildStart f c) (d.innerChildFinish f c) t) =
          lineMap (a (φ c).1) (b (φ c).1)
            (lineMap (B.p (.inr (φ c).1) (φ c).2.castSucc)
              (B.p (.inr (φ c).1) (φ c).2.succ) (if reverse c then 1-t else t)) := by
  subst J
  let C := d.C f
  let J := transportMeshToCartesian coreCartesian C.K
  let o := coreCartesian
  let O := o.toLinearEquiv.toAffineEquiv.toAffineMap
  let T : Set P := o '' d.nativeCorePhysicalMarks f
  let D := Σ e : MeshFrontierEdge J, Fin (B.count (.inr e))
  let path (g : D) (t : ℝ) :=
    lineMap (a g.1) (b g.1) (lineMap (B.p (.inr g.1) g.2.castSucc) (B.p (.inr g.1) g.2.succ) t)
  let L (c : d.CommonInnerChild f) := o (d.innerChildStart f c)
  let R (c : d.CommonInnerChild f) := o (d.innerChildFinish f c)
  have hHull (g : MeshFrontierEdge J) : convexHull ℝ (g.val : Set P) = segment ℝ (a g) (b g) := by
    rw [hEnds,Finset.coe_insert,Finset.coe_singleton,convexHull_pair]
  have hNe (g : MeshFrontierEdge J) : a g ≠ b g := by
    intro h
    have hcard := g.property.2.1
    rw [hEnds g,h] at hcard
    simp at hcard
  obtain ⟨_,_,γ,hγ⟩ := transportMeshToCartesian_frontier_data o C.K C.finite C.pure
  have hTransport (g : MeshFrontierEdge C.K) :
      o '' convexHull ℝ (g.val : Set Q) = segment ℝ (a (γ g)) (b (γ g)) := by
    rw [← hHull,hγ,Finset.coe_image]
    exact O.image_convexHull _
  have hNoMark (c : d.CommonInnerChild f) : Disjoint (openSegment ℝ (L c) (R c)) T := by
    change Disjoint (openSegment ℝ (O (d.innerChildStart f c)) (O (d.innerChildFinish f c))) _
    rw [← image_openSegment ℝ]
    exact (disjoint_image_iff o.injective).mpr (d.innerChild_open_disjoint_marks f c)
  have hMatch (c : d.CommonInnerChild f) :
      ∃ (g : D) (r : Bool), ∀ t : ℝ, lineMap (L c) (R c) t = path g (if r then 1-t else t) := by
    obtain ⟨g,hg,_⟩ := d.commonChordChild_existsUnique_nativeEdge f c.1 c.2
    change segment ℝ (d.innerChildStart f c) (d.innerChildFinish f c) ⊆ _ at hg
    have h : segment ℝ (L c) (R c) ⊆ segment ℝ (a (γ g)) (b (γ g)) := by
      rw [← hTransport]
      change segment ℝ (O (d.innerChildStart f c)) (O (d.innerChildFinish f c)) ⊆ _
      rw [← image_segment ℝ]
      exact image_mono hg
    obtain ⟨hL,hR⟩ := d.innerChild_endpoints_marked f c
    obtain ⟨j,r,hr⟩ := markedAffineChild_eq_consecutive (o.injective.ne (d.innerChild_distinct f c))
      (h (left_mem_segment ℝ _ _)) (h (right_mem_segment ℝ _ _))
      (mem_image_of_mem o hL) (mem_image_of_mem o hR) (hNoMark c)
      (B.ordered _) (B.first _) (B.last _) (B.nodes (.inr (γ g)))
    exact ⟨⟨γ g,j⟩,r,hr⟩
  choose φ rev hφ using hMatch
  have hMapped (c : d.CommonInnerChild f) (t : ℝ) :
      o (lineMap (d.innerChildStart f c) (d.innerChildFinish f c) t) =
        lineMap (L c) (R c) t :=
    O.apply_lineMap _ _ _
  have hInjective : Injective φ := by
    intro c c' he
    by_contra! hn
    have hmid (c : d.CommonInnerChild f) : lineMap (L c) (R c) (1/2 : ℝ) = path (φ c) (1/2) := by
      rw [hφ]
      congr 1
      split <;> norm_num
    have hEq : lineMap (d.innerChildStart f c) (d.innerChildFinish f c) (1/2 : ℝ) =
        lineMap (d.innerChildStart f c') (d.innerChildFinish f c') (1/2 : ℝ) := by
      apply o.injective
      rw [hMapped,hMapped,hmid,hmid,he]
    have hm (e : d.CommonInnerChild f) :
        lineMap (d.innerChildStart f e) (d.innerChildFinish f e) (1/2 : ℝ) ∈
          openSegment ℝ (d.innerChildStart f e) (d.innerChildFinish f e) :=
      lineMap_mem_openSegment ℝ _ _ (by norm_num)
    exact disjoint_left.mp (d.pairwise_innerChild_open_disjoint f hn) (hm c) (hEq ▸ hm c')
  have hParam (g : D) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
      lineMap (B.p (.inr g.1) g.2.castSucc) (B.p (.inr g.1) g.2.succ) t ∈
        Ioo (B.p (.inr g.1) g.2.castSucc) (B.p (.inr g.1) g.2.succ) :=
    openSegment_eq_Ioo (B.ordered _ Fin.castSucc_lt_succ) ▸ lineMap_mem_openSegment ℝ _ _ ht
  have hEO (g : D) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : path g t ∈ openSegment ℝ (a g.1) (b g.1) := by
    let p := B.p (.inr g.1)
    have hs := hParam g ht
    refine lineMap_mem_openSegment ℝ _ _ ⟨?_,?_⟩
    · exact (by
        have h : 0 ≤ p g.2.castSucc := (B.first _).symm ▸ (B.ordered _).monotone (Fin.zero_le _)
        exact h.trans_lt hs.1)
    · exact hs.2.trans_le ((B.last _).symm ▸ (B.ordered _).monotone (Fin.le_last _))
  have hSurj : Surjective φ := by
    intro g
    let x := path g (1/2)
    let z := o.symm x
    have hxO : x ∈ openSegment ℝ (a g.1) (b g.1) := hEO g (by norm_num)
    have hxF : x ∈ frontier J.space := g.1.property.2.2 ((hHull g.1).symm ▸ openSegment_subset_segment ℝ _ _ hxO)
    have hFront : o '' frontier C.K.space = frontier J.space := by
      rw [transportMeshToCartesian_space]
      exact o.toHomeomorph.image_frontier _
    have hzF : z ∈ frontier C.K.space := by
      obtain ⟨y,hy,hyx⟩ := hFront.symm ▸ hxF
      have he : y = z := o.injective (hyx.trans (o.apply_symm_apply x).symm)
      exact he ▸ hy
    obtain ⟨c,hc⟩ := mem_iUnion.mp (d.innerChild_cover_frontier f ▸ hzF)
    obtain ⟨t,ht,hc⟩ := (segment_eq_image_lineMap ℝ _ _).subset hc
    have hLine : lineMap (L c) (R c) t = x :=
      (hMapped c t).symm.trans ((congrArg o hc).trans (o.apply_symm_apply x))
    have hxOpen : x ∈ openSegment ℝ
        (lineMap (a g.1) (b g.1) (B.p (.inr g.1) g.2.castSucc))
        (lineMap (a g.1) (b g.1) (B.p (.inr g.1) g.2.succ)) := by
      rw [← image_openSegment ℝ,openSegment_eq_Ioo (B.ordered _ Fin.castSucc_lt_succ)]
      exact mem_image_of_mem _ (hParam g (by norm_num))
    have hxNo : x ∉ T := fun hz ↦ disjoint_left.mp
      (consecutiveAffineChild_open_disjoint_marks (B.ordered _) (B.first _) (B.last _)
        (B.nodes (.inr g.1)) g.2) hxOpen hz
    have htOpen : t ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩
      · intro he
        have h : L c = x := by simpa only [← he,lineMap_apply_zero] using hLine
        exact hxNo (h ▸ mem_image_of_mem o (d.innerChild_endpoints_marked f c).1)
      · intro he
        have h : R c = x := by simpa only [he,lineMap_apply_one] using hLine
        exact hxNo (h ▸ mem_image_of_mem o (d.innerChild_endpoints_marked f c).2)
    let u := if rev c then 1-t else t
    have hu : u ∈ Ioo (0 : ℝ) 1 := by
      dsimp [u]
      split
      · exact ⟨by linarith [htOpen.2],by linarith [htOpen.1]⟩
      · exact htOpen
    have he : path (φ c) u = x := (hφ c t).symm.trans hLine
    have hEdge : g.1 = (φ c).1 :=
      equal_native_edges_of_open_contact (hEnds g.1) (hNe g.1) hxO
        ((hHull (φ c).1).symm ▸ openSegment_subset_segment ℝ _ _ (he ▸ hEO (φ c) hu))
    refine ⟨c,?_⟩
    let q := B.p (.inr g.1)
    let j : Fin (B.count (.inr g.1)) := Fin.cast (congrArg (fun e ↦ B.count (.inr e)) hEdge.symm) (φ c).2
    have hg' : φ c = ⟨g.1,j⟩ := Sigma.ext hEdge.symm
      ((Fin.heq_ext_iff (congrArg (fun e ↦ B.count (.inr e)) hEdge.symm)).mpr rfl)
    have hth : lineMap (q j.castSucc) (q j.succ) u =
        lineMap (q g.2.castSucc) (q g.2.succ) (1/2 : ℝ) := by
      apply lineMap_injective ℝ (hNe g.1)
      change path ⟨g.1,j⟩ u = x
      rw [← hg']
      exact he
    have hj := hParam ⟨g.1,j⟩ hu
    have hk := hParam g (t := (1/2 : ℝ)) (by norm_num)
    have hc' : j = g.2 := by
      apply le_antisymm
      · by_contra! h
        have hm := (B.ordered (.inr g.1)).monotone (show g.2.succ ≤ j.castSucc from Nat.succ_le_of_lt h)
        exact (hk.2.trans_le hm).not_ge (hth ▸ hj.1.le)
      · by_contra! h
        have hm := (B.ordered (.inr g.1)).monotone (show j.succ ≤ g.2.castSucc from Nat.succ_le_of_lt h)
        exact (hj.2.trans_le hm).not_ge (hth.symm ▸ hk.1.le)
    exact hg'.trans (congrArg (Sigma.mk g.1) hc')
  exact ⟨Equiv.ofBijective φ ⟨hInjective,hSurj⟩,rev,fun c t ↦ (hMapped c t).trans (hφ c t)⟩

/-- A native marked core can be chosen with explicit recognition of
the endpoints of each old frontier edge. The same data carries the
complete panel-to-child pairing and its orientation. -/
public theorem exists_nativeCoreFanSubdivision_with_frontierEndpoints :
    let J := transportMeshToCartesian coreCartesian (d.C f).K
    ∃ side : PlanarMeshFace J × Fin 3 ≃ (MeshInteriorEdge J × Fin 2) ⊕ MeshFrontierEdge J,
      ∃ a b : MeshFrontierEdge J → P,
        (∀ i j, planarMeshSideEndpoints J (side.symm (.inl (i,j))) = i.val) ∧
        (∀ e, planarMeshSideEndpoints J (side.symm (.inr e)) = e.val) ∧
        (∀ e, e.val = {a e,b e}) ∧
        Nonempty (NativeCoreMarkedSubdivision J side a b (coreCartesian '' d.nativeCorePhysicalMarks f)) := by
  intro J
  obtain ⟨hJF,hPure,_,_⟩ := transportMeshToCartesian_frontier_data coreCartesian
    (d.C f).K (d.C f).finite (d.C f).pure
  let : Finite J.faces := hJF
  obtain ⟨side,hI,hB⟩ := exists_planarMeshCoreSidePairing J hPure
  have hPair (i : MeshFrontierEdge J) : ∃ a b : P, i.val = {a,b} := by
    obtain ⟨a,b,_,h⟩ := Finset.card_eq_two.mp i.property.2.1
    exact ⟨a,b,h⟩
  choose a b hPair using hPair
  exact ⟨side,a,b,hI,hB,hPair,exists_nativeCoreMarkedSubdivision J side hI a b
    (fun e ↦ (hB e).trans (hPair e)) ((d.nativeCorePhysicalMarks_finite f).image _)⟩

end LeanGeometry.Ilmanen1995.RegularBallSharedChordData
