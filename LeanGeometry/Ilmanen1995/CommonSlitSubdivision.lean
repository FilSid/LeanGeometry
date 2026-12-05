module

public import LeanGeometry.Ilmanen1995.PlanarCrosscutContacts
public import LeanGeometry.Ilmanen1995.EmbeddedPeriodicEdgeGraph
import Mathlib.Order.Interval.Set.Union
import Mathlib.Data.Finset.Sort

/-! # A common finite subdivision of embedded material intervals -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Set Topology

local notation "I" => Icc (0 : ℝ) 1
local notation "I°" => Ioo (0 : ℝ) 1

/-- The strictly ordered nodes of an embedded interval consist exactly of
its marked times and its two original endpoint times. -/
public theorem exists_unitInterval_subdivision_nodes {T : Set ℝ} (hT : T.Finite) (hIn : T ⊆ I) :
    ∃ (n : ℕ) (p : Fin (n+1) → ℝ), 0 < n ∧ StrictMono p ∧ p 0 = 0 ∧
      p (Fin.last n) = 1 ∧ range p = insert 0 (insert 1 T) := by
  classical
  let V : Finset ℝ := insert 0 (insert 1 hT.toFinset)
  have hCard : 2 ≤ V.card := by
    have hsub : ({0,1} : Finset ℝ) ⊆ V := by simp [V,Finset.insert_subset_iff]
    have h := Finset.card_le_card hsub
    rwa [show ({0,1} : Finset ℝ).card = 2 by norm_num] at h
  let n := V.card - 1
  have hn : 0 < n := by dsimp [n]; omega
  have hEq : V.card = n+1 := by dsimp [n]; omega
  let p := V.orderEmbOfFin hEq
  have hp := p.strictMono
  have hR : range p = insert 0 (insert 1 T) := by
    rw [V.range_orderEmbOfFin hEq]
    simp only [V,Finset.coe_insert,hT.coe_toFinset]
  have hSub : range p ⊆ I := by
    rw [hR]
    exact insert_subset_iff.mpr ⟨⟨le_rfl,zero_le_one⟩,insert_subset_iff.mpr ⟨⟨zero_le_one,le_rfl⟩,hIn⟩⟩
  have h0 : (0 : ℝ) ∈ range p := hR.symm ▸ mem_insert _ _
  have h1 : (1 : ℝ) ∈ range p := hR.symm ▸ mem_insert_of_mem _ (mem_insert _ _)
  obtain ⟨j,hj⟩ := h0
  obtain ⟨k,hk⟩ := h1
  exact ⟨n,p,hn,hp,
    ((hp.monotone (Fin.zero_le j)).trans hj.le).antisymm (hSub (mem_range_self 0)).1,
    (hSub (mem_range_self _)).2.antisymm (hk.ge.trans (hp.monotone (Fin.le_last k))),hR⟩

private theorem mem_closed_cell {n : ℕ} (hn : 0 < n) {p : Fin (n+1) → ℝ}
    (hp : StrictMono p) {t : ℝ} (ht : t ∈ Icc (p 0) (p (Fin.last n))) :
    ∃ j : Fin n, t ∈ Icc (p j.castSucc) (p j.succ) := by
  by_cases he : t = p 0
  · let j : Fin n := ⟨0,hn⟩
    refine ⟨j,?_⟩
    have hEq : t = p j.castSucc := he
    rw [hEq]
    exact left_mem_Icc.mpr (hp.monotone (Fin.castSucc_le_succ j))
  · let f (k : ℕ) := if h : k < n+1 then p ⟨k,h⟩ else p 0
    have h0 : f 0 = p 0 := by
      simp only [f,dite_eq_left (Nat.zero_lt_succ n)]
      rfl
    have h1 : f n = p (Fin.last n) := by
      simp only [f,dite_eq_left (Nat.lt_succ_self n)]
      rfl
    have hT : t ∈ Ioc (f 0) (f n) := by
      rw [h0,h1]
      exact ⟨lt_of_le_of_ne ht.1 (Ne.symm he),ht.2⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp (Ioc_subset_biUnion_Ioc n f hT)
    obtain ⟨hk',hkT⟩ := mem_iUnion.mp hk
    have hk' := Finset.mem_range.mp hk'
    let j : Fin n := ⟨k,hk'⟩
    have hL : f k = p j.castSucc := by
      simp only [f,dite_eq_left (Nat.lt_succ_of_lt hk')]
      rfl
    have hR : f (k+1) = p j.succ := by
      simp only [f,dite_eq_left (Nat.succ_lt_succ hk')]
      rfl
    exact ⟨j,Ioc_subset_Icc_self (by simpa only [hL,hR] using hkT)⟩

private theorem node_notMem_open_cell {n : ℕ} {p : Fin (n+1) → ℝ} (hp : StrictMono p)
    (k : Fin (n+1)) (j : Fin n) : p k ∉ Ioo (p j.castSucc) (p j.succ) := by
  intro h
  have hl := hp.lt_iff_lt.mp h.1
  have hr := hp.lt_iff_lt.mp h.2
  change j.val < k.val at hl
  change k.val < j.val+1 at hr
  omega

/-- A subdivision of genuine, possibly nonperiodic material arcs.
The edge carrier notation records only the parameter intervals and is
shared with the periodic graph interface. -/
public structure MaterialIntervalSubdivision {ι X : Type*} [TopologicalSpace X]
    (γ : ι → ℝ → X) (M : Set X) (n : ι → ℕ) (p : ∀ i, Fin (n i+1) → ℝ) : Prop where
  ordered (i : ι) : 0 < n i ∧ StrictMono (p i) ∧ p i 0 = 0 ∧ p i (Fin.last (n i)) = 1
  times (i : ι) : range (p i) = insert 0 (insert 1 (I ∩ γ i ⁻¹' M))
  nodes (i : ι) : range (γ i ∘ p i) = insert (γ i 0) (insert (γ i 1) (M ∩ γ i '' I))
  cover (i : ι) : γ i '' I = ⋃ j : Fin (n i), periodicGraphClosedEdge γ p ⟨i,j⟩
  embed (d : Σ i, Fin (n i)) : IsClosedEmbedding (fun t : I ↦ periodicGraphEdgePath γ p d t.val)
  carrier (d : Σ i, Fin (n i)) : periodicGraphEdgePath γ p d '' I = periodicGraphClosedEdge γ p d
  interior (d : Σ i, Fin (n i)) : periodicGraphEdgePath γ p d '' I° = periodicGraphOpenEdge γ p d
  ends (d : Σ i, Fin (n i)) :
    periodicGraphEdgePath γ p d 0 = periodicEdgeEndpoint γ p (d,false) ∧
      periodicGraphEdgePath γ p d 1 = periodicEdgeEndpoint γ p (d,true)
  avoids_marks (d : Σ i, Fin (n i)) : Disjoint (periodicGraphOpenEdge γ p d) M
  avoids_ends (d e : Σ i, Fin (n i)) :
    Disjoint (periodicGraphOpenEdge γ p d) (periodicGraphEdgeEndpoints γ p e)
  avoids_other (d e : Σ i, Fin (n i)) : d ≠ e →
    Disjoint (periodicGraphOpenEdge γ p d) (periodicGraphClosedEdge γ p e)
  meet (d e : Σ i, Fin (n i)) : d ≠ e →
    periodicGraphClosedEdge γ p d ∩ periodicGraphClosedEdge γ p e =
      periodicGraphEdgeEndpoints γ p d ∩ periodicGraphEdgeEndpoints γ p e

/-- Mark all common physical points before subdividing any edge. The
intervals retain their exact source parameters and no open refined edge
contains another edge or a marked contact. -/
public theorem exists_common_materialIntervalSubdivision
    {ι X : Type*} [TopologicalSpace X] [T2Space X]
    (γ : ι → ℝ → X) (M : Set X) (hM : M.Finite)
    (hC : ∀ i, ContinuousOn (γ i) I) (hInj : ∀ i, InjOn (γ i) I)
    (hContacts : ∀ i j, i ≠ j → γ i '' I ∩ γ j '' I ⊆ M) :
    ∃ (n : ι → ℕ) (p : ∀ i, Fin (n i+1) → ℝ), MaterialIntervalSubdivision γ M n p := by
  classical
  let T (i : ι) := I ∩ γ i ⁻¹' M
  have hT (i : ι) : (T i).Finite :=
    hM.of_injOn (f := γ i) (fun _ hx ↦ hx.2) ((hInj i).mono inter_subset_left)
  choose n p hn hp h0 h1 hTimes using fun i ↦
    exists_unitInterval_subdivision_nodes (hT i) inter_subset_left
  let E := Σ i, Fin (n i)
  let L (d : E) := p d.1 d.2.castSucc
  let R (d : E) := p d.1 d.2.succ
  let C (d : E) := periodicGraphClosedEdge γ p d
  let O (d : E) := periodicGraphOpenEdge γ p d
  let P (d : E) := periodicGraphEdgeEndpoints γ p d
  have hPmem (i : ι) (k : Fin (n i+1)) : p i k ∈ I :=
    ⟨h0 i ▸ (hp i).monotone (Fin.zero_le k), h1 i ▸ (hp i).monotone (Fin.le_last k)⟩
  have hLR (d : E) : L d < R d := hp d.1 Fin.castSucc_lt_succ
  have hCR (d : E) : Icc (L d) (R d) ⊆ I :=
    Icc_subset_Icc (hPmem d.1 d.2.castSucc).1 (hPmem d.1 d.2.succ).2
  have hCover : ∀ i, γ i '' I = ⋃ j : Fin (n i), C ⟨i,j⟩ := by
    intro i
    refine subset_antisymm ?_ (iUnion_subset fun j ↦ image_mono (hCR ⟨i,j⟩))
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨j,hj⟩ := mem_closed_cell (hn i) (hp i) (by simpa only [h0 i,h1 i] using ht)
    exact mem_iUnion.mpr ⟨j,mem_image_of_mem _ hj⟩
  have hMark (i : ι) : M ∩ γ i '' I ⊆ range (γ i ∘ p i) := by
    rintro _ ⟨htM,t,ht,rfl⟩
    obtain ⟨k,hk⟩ : t ∈ range (p i) := (hTimes i).symm ▸
      mem_insert_of_mem _ (mem_insert_of_mem _ (show t ∈ T i from ⟨ht,htM⟩))
    exact ⟨k,congrArg (γ i) hk⟩
  have hNodes (i : ι) : range (γ i ∘ p i) = insert (γ i 0) (insert (γ i 1) (M ∩ γ i '' I)) := by
    refine subset_antisymm ?_ (insert_subset_iff.mpr ⟨⟨0,congrArg (γ i) (h0 i)⟩,
      insert_subset_iff.mpr ⟨⟨Fin.last (n i),congrArg (γ i) (h1 i)⟩,hMark i⟩⟩)
    rintro _ ⟨k,rfl⟩
    have hk : p i k ∈ insert 0 (insert 1 (T i)) := hTimes i ▸ mem_range_self k
    rcases mem_insert_iff.mp hk with h | h
    · exact mem_insert_iff.mpr (Or.inl (congrArg (γ i) h))
    · apply mem_insert_of_mem
      rcases mem_insert_iff.mp h with h | h
      · exact mem_insert_iff.mpr (Or.inl (congrArg (γ i) h))
      · exact mem_insert_of_mem _ ⟨h.2,mem_image_of_mem _ h.1⟩
  have hAvoidNodes (d : E) : Disjoint (O d) (range (γ d.1 ∘ p d.1)) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨u,hu,rfl⟩ ⟨k,hk⟩
    have hEq := hInj d.1 (hPmem d.1 k) (hCR d (Ioo_subset_Icc_self hu)) hk
    exact node_notMem_open_cell (hp d.1) k d.2 (hEq.symm ▸ hu)
  have hAvoidM (d : E) : Disjoint (O d) M := by
    refine disjoint_left.mpr fun x hx hm ↦ ?_
    exact disjoint_left.mp (hAvoidNodes d) hx
      (hMark d.1 ⟨hm,image_mono (Ioo_subset_Icc_self.trans (hCR d)) hx⟩)
  have hPC (d : E) : P d ⊆ C d := by
    intro x hx
    rcases (show x = γ d.1 (L d) ∨ x = γ d.1 (R d) from hx) with rfl | rfl
    · exact mem_image_of_mem _ (left_mem_Icc.mpr (hLR d).le)
    · exact mem_image_of_mem _ (right_mem_Icc.mpr (hLR d).le)
  have hPN (d : E) : P d ⊆ range (γ d.1 ∘ p d.1) := by
    intro x hx
    rcases (show x = γ d.1 (L d) ∨ x = γ d.1 (R d) from hx) with rfl | rfl
    · exact mem_range_self d.2.castSucc
    · exact mem_range_self d.2.succ
  have hParts (d : E) : C d = O d ∪ P d := by
    refine subset_antisymm ?_ (union_subset (image_mono Ioo_subset_Icc_self) (hPC d))
    rintro _ ⟨t,ht,rfl⟩
    by_cases hL : L d = t
    · exact Or.inr (hL ▸ mem_insert _ _)
    by_cases hR : t = R d
    · exact Or.inr (hR.symm ▸ mem_insert_of_mem _ (mem_singleton _))
    exact Or.inl (mem_image_of_mem _ ⟨lt_of_le_of_ne ht.1 hL,lt_of_le_of_ne ht.2 hR⟩)
  have hAvoidOwner (d e : E) (hne : d.1 ≠ e.1) : Disjoint (O d) (C e) := by
    refine disjoint_left.mpr fun x hx hy ↦ ?_
    exact disjoint_left.mp (hAvoidM d) hx
      (hContacts d.1 e.1 hne ⟨image_mono (Ioo_subset_Icc_self.trans (hCR d)) hx,
        image_mono (hCR e) hy⟩)
  have hAvoidE (d e : E) : Disjoint (O d) (P e) := by
    by_cases h : d.1 = e.1
    · obtain ⟨i,j⟩ := d
      obtain ⟨i',j'⟩ := e
      change i = i' at h
      subst i'
      exact (hAvoidNodes ⟨i,j⟩).mono_right (hPN ⟨i,j'⟩)
    · exact (hAvoidOwner d e h).mono_right (hPC e)
  have hAvoidC (d e : E) (hne : d ≠ e) : Disjoint (O d) (C e) := by
    by_cases h : d.1 = e.1
    · obtain ⟨i,j⟩ := d
      obtain ⟨i',k⟩ := e
      change i = i' at h
      subst i'
      have hjk : j ≠ k := fun h ↦ hne (h ▸ rfl)
      refine disjoint_left.mpr ?_
      rintro _ ⟨t,ht,rfl⟩ ⟨s,hs,he⟩
      have he' : s = t :=
        hInj i (hCR ⟨i,k⟩ hs) (hCR ⟨i,j⟩ (Ioo_subset_Icc_self ht)) he
      have hs : t ∈ Icc (L ⟨i,k⟩) (R ⟨i,k⟩) := he' ▸ hs
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hh : j.succ ≤ k.castSucc := hlt
        exact ht.2.not_ge ((hp i).monotone hh |>.trans hs.1)
      · have hh : k.succ ≤ j.castSucc := hgt
        exact ht.1.not_ge (hs.2.trans ((hp i).monotone hh))
    · exact hAvoidOwner d e h
  have hAffine (d : E) : lineMap (L d) (R d) '' I = Icc (L d) (R d) :=
    (segment_eq_image_lineMap ℝ (L d) (R d)).symm.trans (segment_eq_Icc (hLR d).le)
  have hAffineO (d : E) : lineMap (L d) (R d) '' I° = Ioo (L d) (R d) :=
    (openSegment_eq_image_lineMap ℝ (L d) (R d)).symm.trans (openSegment_eq_Ioo (hLR d))
  refine ⟨n,p,⟨fun i ↦ ⟨hn i,hp i,h0 i,h1 i⟩,hTimes,hNodes,hCover,?_,?_,?_,?_,hAvoidM,hAvoidE,hAvoidC,?_⟩⟩
  · intro d
    have hLimg : MapsTo (lineMap (L d) (R d)) I I :=
      fun t ht ↦ hCR d (hAffine d ▸ mem_image_of_mem _ ht)
    have hCont : Continuous (fun t : I ↦ periodicGraphEdgePath γ p d t.val) :=
      continuousOn_univ.mp (((hC d.1).comp AffineMap.lineMap_continuous.continuousOn hLimg).comp
        continuous_subtype_val.continuousOn (fun t _ ↦ t.property))
    refine hCont.isClosedEmbedding ?_
    intro s t he
    exact Subtype.ext (lineMap_injective ℝ (hLR d).ne
      (hInj d.1 (hLimg s.property) (hLimg t.property) he))
  · intro d
    exact (image_image (γ d.1) (lineMap (L d) (R d)) I).symm.trans
      (congrArg (image (γ d.1)) (hAffine d))
  · intro d
    exact (image_image (γ d.1) (lineMap (L d) (R d)) I°).symm.trans
      (congrArg (image (γ d.1)) (hAffineO d))
  · intro d
    exact ⟨congrArg (γ d.1) (lineMap_apply_zero _ _),congrArg (γ d.1) (lineMap_apply_one _ _)⟩
  · intro d e hne
    refine subset_antisymm ?_ (inter_subset_inter (hPC d) (hPC e))
    rintro x ⟨hx,hy⟩
    exact ⟨(show x ∈ O d ∪ P d from hParts d ▸ hx).resolve_left
      (fun h ↦ disjoint_left.mp (hAvoidC d e hne) h hy),
      (show x ∈ O e ∪ P e from hParts e ▸ hy).resolve_left
        (fun h ↦ disjoint_left.mp (hAvoidC e d hne.symm) h hx)⟩


/-- Physical marks consisting of every endpoint in a finite family of
material intervals. Equal points are marked only once. -/
@[expose] public def materialIntervalEndpointSet {ι X : Type*} (γ : ι → ℝ → X) : Set X :=
  range (fun i ↦ γ i 0) ∪ range (fun i ↦ γ i 1)

/-- Mark endpoints from the entire family at once. A material point
that is an endpoint of any source arc is retained as a node on every
other source arc containing that point. -/
public theorem exists_endpointMarked_materialIntervalSubdivision
    {ι X : Type*} [Finite ι] [TopologicalSpace X] [T2Space X]
    (γ : ι → ℝ → X) (hC : ∀ i, ContinuousOn (γ i) I) (hInj : ∀ i, InjOn (γ i) I)
    (hContact : ∀ i j, i ≠ j → γ i '' I ∩ γ j '' I ⊆ materialIntervalEndpointSet γ) :
    ∃ (n : ι → ℕ) (p : ∀ i, Fin (n i+1) → ℝ),
      MaterialIntervalSubdivision γ (materialIntervalEndpointSet γ) n p :=
  exists_common_materialIntervalSubdivision γ _ ((finite_range _).union (finite_range _))
    hC hInj hContact

private theorem list_eq_take_cons_get {α : Type*} (l : List α) (i : Fin l.length) :
    l = l.take i.val ++ l[i.val] :: l.drop (i.val+1) := by
  conv_lhs => rw [← List.take_append_drop i.val l]
  rw [List.drop_eq_getElem_cons i.isLt]

private theorem list_get_mem_take {α : Type*} (l : List α) (i : Fin l.length) {j : ℕ}
    (h : i.val < j) : l[i.val] ∈ l.take j := by
  have hi : i.val < (l.take j).length := by rw [List.length_take]; omega
  have hM : (l.take j)[i.val] ∈ l.take j := List.getElem_mem hi
  simpa only [List.getElem_take] using hM

private theorem properCrosscut_get {U : Set ℂ} {cuts : List (ℂ × ℂ)}
    (h : ProperPlanarCrosscutChain U cuts) (i : Fin cuts.length) :
    ProperPlanarCrosscut (planarCrosscutDomain U (cuts.take i.val))
      cuts[i.val].1 cuts[i.val].2 := by
  have h' : ProperPlanarCrosscutChain U
      (cuts.take i.val ++ cuts[i.val] :: cuts.drop (i.val+1)) := list_eq_take_cons_get cuts i ▸ h
  generalize hE : cuts[i.val] = e at h' ⊢
  rcases e with ⟨p,q⟩
  exact h'.at_step

/-- Any contact of two different cuts in the actual sequence is one
of the later cut's endpoints. This uses the intermediate cut domain. -/
public theorem ProperPlanarCrosscutChain.get_later_contact
    {U : Set ℂ} {cuts : List (ℂ × ℂ)} (h : ProperPlanarCrosscutChain U cuts)
    (i j : Fin cuts.length) (hij : i.val < j.val) :
    segment ℝ cuts[i.val].1 cuts[i.val].2 ∩ segment ℝ cuts[j.val].1 cuts[j.val].2 ⊆
      ({cuts[j.val].1,cuts[j.val].2} : Set ℂ) := by
  have hJ := properCrosscut_get h j
  have hOld : segment ℝ cuts[i.val].1 cuts[i.val].2 ⊆
      (planarCrosscutDomain U (cuts.take j.val))ᶜ := by
    intro x hx hX
    exact disjoint_left.mp
      ((planarCrosscutDomain_subset_avoiding U (cuts.take j.val)).2 _ (list_get_mem_take cuts i hij))
      hX hx
  rintro x ⟨hx,hy⟩
  exact hJ.meets_complement ▸ ⟨hy,hOld hx⟩

/-- The unaltered straight parametrizations of the indexed cut list. -/
@[expose] public noncomputable def planarSlitPath (cuts : List (ℂ × ℂ)) (i : Fin cuts.length) : ℝ → ℂ :=
  lineMap cuts[i.val].1 cuts[i.val].2

/-- All existing boundary arcs and every slit in the proper sequential
chain receive a single, synchronized finite subdivision. On each slit
the new vertices are exactly the preimages of endpoints anywhere in
the complete family, including endpoints of later slits. -/
public theorem ProperPlanarCrosscutChain.exists_common_slit_subdivision
    {U : Set ℂ} {cuts : List (ℂ × ℂ)} (h : ProperPlanarCrosscutChain U cuts)
    {ι : Type*} [Finite ι] (α : ι → ℝ → ℂ)
    (hαC : ∀ i, ContinuousOn (α i) I) (hαI : ∀ i, InjOn (α i) I)
    (hαSide : ∀ i, α i '' I ⊆ Uᶜ)
    (hαContact : ∀ i j, i ≠ j → α i '' I ∩ α j '' I ⊆ materialIntervalEndpointSet α) :
    let γ := Sum.elim α (planarSlitPath cuts)
    ∃ (n : ι ⊕ Fin cuts.length → ℕ) (p : ∀ i, Fin (n i+1) → ℝ),
      MaterialIntervalSubdivision γ (materialIntervalEndpointSet γ) n p := by
  intro γ
  have hSeg (i : Fin cuts.length) :
      planarSlitPath cuts i '' I = segment ℝ cuts[i.val].1 cuts[i.val].2 :=
    (segment_eq_image_lineMap ℝ _ _).symm
  have hMark (i : Fin cuts.length) :
      ({cuts[i.val].1,cuts[i.val].2} : Set ℂ) ⊆ materialIntervalEndpointSet γ := by
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | hx
    · exact Or.inl ⟨.inr i,lineMap_apply_zero _ _⟩
    · rw [mem_singleton_iff] at hx
      subst x
      exact Or.inr ⟨.inr i,lineMap_apply_one _ _⟩
  have hMixed (i : ι) (j : Fin cuts.length) :
      α i '' I ∩ planarSlitPath cuts j '' I ⊆ materialIntervalEndpointSet γ := by
    rw [hSeg]
    rintro x ⟨hx,hy⟩
    have hNot := hαSide i hx
    have hLocal : x ∈ (planarCrosscutDomain U (cuts.take j.val))ᶜ := fun hz ↦
      hNot ((planarCrosscutDomain_subset_avoiding U (cuts.take j.val)).1 hz)
    exact hMark j ((properCrosscut_get h j).meets_complement ▸ ⟨hy,hLocal⟩)
  refine exists_endpointMarked_materialIntervalSubdivision γ ?_ ?_ ?_
  · rintro (i|i)
    · exact hαC i
    · exact AffineMap.lineMap_continuous.continuousOn
  · rintro (i|i)
    · exact hαI i
    · exact (lineMap_injective ℝ (properCrosscut_get h i).distinct).injOn
  · rintro (i|i) (j|j) hne
    · intro x hx
      have hX := hαContact i j (fun heq ↦ hne (congrArg Sum.inl heq)) hx
      rcases hX with hX | hX
      · obtain ⟨k,hk⟩ := hX
        exact Or.inl ⟨.inl k,hk⟩
      · obtain ⟨k,hk⟩ := hX
        exact Or.inr ⟨.inl k,hk⟩
    · exact hMixed i j
    · exact (inter_comm _ _).symm ▸ hMixed j i
    · change planarSlitPath cuts i '' I ∩ planarSlitPath cuts j '' I ⊆ _
      rw [hSeg,hSeg]
      have hij : i.val ≠ j.val := fun hh ↦ hne (congrArg Sum.inr (Fin.ext hh))
      rcases lt_or_gt_of_ne hij with hij | hji
      · exact (h.get_later_contact i j hij).trans (hMark j)
      · rw [inter_comm]
        exact (h.get_later_contact j i hji).trans (hMark i)

end LeanGeometry.Ilmanen1995
