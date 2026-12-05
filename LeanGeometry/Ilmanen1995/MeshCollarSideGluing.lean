module

public import LeanGeometry.Ilmanen1995.OrientedPolygonCollarCore
public import LeanGeometry.Ilmanen1995.PeriodicChordBandIncidence
public import LeanGeometry.Ilmanen1995.PlanarMeshEdgeOccurrences
public import LeanGeometry.Ilmanen1995.RefinedCyclicSuccessor

/-! # Occurrences of the actual refined seam between a polygonal core and its collar -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Geometry Set

local notation "Plane" => Schoenflies.Plane
local notation "I" => Icc (0 : ℝ) 1

/-- A native edge of the geometric core entirely on its actual frontier. -/
@[expose] public def MeshFrontierEdge {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (K : SimplicialComplex ℝ E) :=
  {s : Finset E // s ∈ K.faces ∧ s.card = 2 ∧ convexHull ℝ (s : Set E) ⊆ frontier K.space}

private theorem edge_pair_from_interior_inter
    (K : SimplicialComplex ℝ Plane) [DecidableEq Plane] {s : Finset Plane}
    {a b : Plane} (hab : a ≠ b) (he : ({a,b} : Finset Plane) ∈ K.faces)
    (hs : s ∈ K.faces) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hx : lineMap a b t ∈ convexHull ℝ (s : Set Plane)) :
    ({a,b} : Finset Plane) ⊆ s := by
  have hSeg : lineMap a b t ∈ convexHull ℝ (({a,b} : Finset Plane) : Set Plane) := by
    rw [Finset.coe_insert,Finset.coe_singleton,convexHull_pair]
    exact lineMap_mem_segment ℝ a b (Ioo_subset_Icc_self ht)
  have hxcap : lineMap a b t ∈ convexHull ℝ ((({a,b} : Finset Plane) ∩ s : Finset Plane) : Set Plane) := by
    rw [Finset.coe_inter,← K.convexHull_inter_convexHull he hs]
    exact ⟨hSeg,hx⟩
  have hxne (c : Plane) (h : lineMap a b t = c) (hc : c = a ∨ c = b) : False := by
    rcases hc with ha | hb
    · rw [ha] at h
      have heq : lineMap a b t = lineMap a b (0 : ℝ) := by simpa only [lineMap_apply_zero] using h
      exact ht.1.ne' (lineMap_injective ℝ hab heq)
    · rw [hb] at h
      have heq : lineMap a b t = lineMap a b (1 : ℝ) := by simpa only [lineMap_apply_one] using h
      exact ht.2.ne (lineMap_injective ℝ hab heq)
  rw [Finset.insert_subset_iff,Finset.singleton_subset_iff]
  constructor
  · by_contra ha
    have hSub : ((({a,b} : Finset Plane) ∩ s : Finset Plane) : Set Plane) ⊆ {b} := by
      intro z hz
      obtain ⟨h1,h2⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hz)
      rcases Finset.mem_insert.mp h1 with rfl | h1
      · exact (ha h2).elim
      · exact Finset.mem_singleton.mp h1
    have hb := convexHull_mono hSub hxcap
    rw [convexHull_singleton] at hb
    exact hxne b hb (.inr rfl)
  · by_contra hb
    have hSub : ((({a,b} : Finset Plane) ∩ s : Finset Plane) : Set Plane) ⊆ {a} := by
      intro z hz
      obtain ⟨h1,h2⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hz)
      rcases Finset.mem_insert.mp h1 with rfl | h1
      · exact mem_singleton _
      · have hZ : z = b := Finset.mem_singleton.mp h1
        exact (hb (hZ ▸ h2)).elim
    have ha := convexHull_mono hSub hxcap
    rw [convexHull_singleton] at ha
    exact hxne a ha (.inl rfl)

/-- The true mesh frontier edges are exactly the refined original polygon
chords, with a unique refined index for each edge. The proof uses the
common faces of the native simplicial complex, including at collinear
original polygon vertices. -/
public theorem exists_refined_polygon_boundary_edge_equiv
    {m : ℕ} (P : Schoenflies.PrePolygon m) (K : SimplicialComplex ℝ Plane) [DecidableEq Plane]
    (hFrontier : frontier K.space = P.carrier)
    (n : ZMod (m+3) → ℕ) (p : ∀ i, Fin (n i+1) → ℝ)
    (hp : ∀ i, StrictMono (p i)) (hp₀ : ∀ i, p i 0 = 0) (hp₁ : ∀ i, p i (Fin.last (n i)) = 1)
    (hEdge : ∀ (i : ZMod (m+3)) (j : Fin (n i)),
      ({lineMap (P.vertex i) (P.vertex (i+1)) (p i j.castSucc),
        lineMap (P.vertex i) (P.vertex (i+1)) (p i j.succ)} : Finset Plane) ∈ K.faces)
    (hCover : ∀ i, P.edge i = ⋃ j : Fin (n i),
      segment ℝ (lineMap (P.vertex i) (P.vertex (i+1)) (p i j.castSucc))
        (lineMap (P.vertex i) (P.vertex (i+1)) (p i j.succ))) :
    let u (f : Σ i, Fin (n i)) := lineMap (P.vertex f.1) (P.vertex (f.1+1)) (p f.1 f.2.castSucc)
    let v (f : Σ i, Fin (n i)) := lineMap (P.vertex f.1) (P.vertex (f.1+1)) (p f.1 f.2.succ)
    ∃ β : (Σ i, Fin (n i)) ≃ MeshFrontierEdge K,
      (∀ f, (β f).val = {u f,v f}) ∧
      ∀ (s : Finset Plane), s ∈ K.faces → s.card = 2 →
        (∃ a b : Plane, a ≠ b ∧ s = {a,b} ∧
          ∃ t ∈ Ioo (0 : ℝ) 1, lineMap a b t ∈ frontier K.space) →
        convexHull ℝ (s : Set Plane) ⊆ frontier K.space := by
  intro u v
  let η (f : Σ i, Fin (n i)) : Finset Plane := {u f,v f}
  have hParam (i : ZMod (m+3)) (j : Fin (n i+1)) : p i j ∈ I :=
    ⟨hp₀ i ▸ (hp i).monotone (Fin.zero_le _),hp₁ i ▸ (hp i).monotone (Fin.le_last _)⟩
  have hUV (f : Σ i, Fin (n i)) : u f ≠ v f :=
    (lineMap_injective ℝ (P.vertex_ne_succ f.1)).ne ((hp f.1 Fin.castSucc_lt_succ).ne)
  have hHull (f : Σ i, Fin (n i)) : convexHull ℝ (η f : Set Plane) = segment ℝ (u f) (v f) := by
    simp only [η,Finset.coe_insert,Finset.coe_singleton,convexHull_pair]
  have hCh (f : Σ i, Fin (n i)) : segment ℝ (u f) (v f) ⊆ P.edge f.1 := by
    intro x hx
    exact (hCover f.1).symm ▸ mem_iUnion.mpr ⟨f.2,hx⟩
  have hFront (f : Σ i, Fin (n i)) : convexHull ℝ (η f : Set Plane) ⊆ frontier K.space := by
    rw [hFrontier,hHull]
    exact (hCh f).trans (subset_iUnion P.edge f.1)
  let edge (f : Σ i, Fin (n i)) : MeshFrontierEdge K :=
    ⟨η f,hEdge f.1 f.2,Finset.card_pair (hUV f),hFront f⟩
  have hInjective : Injective edge := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ heq
    have hEq : η ⟨i,j⟩ = η ⟨i',j'⟩ := congrArg Subtype.val heq
    by_cases hi : i=i'
    · subst i'
      have hCmp (j k : Fin (n i)) (hjk : j < k) (he : η ⟨i,j⟩ = η ⟨i,k⟩) : False := by
        have hlt : p i j.castSucc < p i k.castSucc := hp i (by exact hjk)
        have hlt' : p i j.castSucc < p i k.succ := hlt.trans (hp i Fin.castSucc_lt_succ)
        have hu : u ⟨i,j⟩ ∈ η ⟨i,k⟩ := he ▸ Finset.mem_insert_self _ _
        have hU : u ⟨i,j⟩ = u ⟨i,k⟩ ∨ u ⟨i,j⟩ = v ⟨i,k⟩ := by
          simpa only [η,Finset.mem_insert,Finset.mem_singleton] using hu
        exact hU.elim (fun h ↦ hlt.ne (lineMap_injective ℝ (P.vertex_ne_succ i) h))
          (fun h ↦ hlt'.ne (lineMap_injective ℝ (P.vertex_ne_succ i) h))
      rcases lt_trichotomy j j' with h | rfl | h
      · exact (hCmp j j' h hEq).elim
      · rfl
      · exact (hCmp j' j h hEq.symm).elim
    · let a := p i j.castSucc
      let b := p i j.succ
      let t : ℝ := (a+b)/2
      have hab : a < b := hp i Fin.castSucc_lt_succ
      have ht : t ∈ Ioo (0 : ℝ) 1 := by
        have h0 := (hParam i j.castSucc).1
        have h1 := (hParam i j.succ).2
        change 0 ≤ a at h0
        change b ≤ 1 at h1
        exact ⟨by dsimp [t]; linarith,by dsimp [t]; linarith⟩
      let x := lineMap (P.vertex i) (P.vertex (i+1)) t
      have hx : x ∈ segment ℝ (u ⟨i,j⟩) (v ⟨i,j⟩) := by
        have hmid : lineMap a b (1/2 : ℝ) = t := by
          rw [lineMap_apply]; dsimp [t]; ring
        have hmid' := ((lineMap (P.vertex i) (P.vertex (i+1))).apply_lineMap a b (1/2 : ℝ))
        rw [hmid] at hmid'
        change x = lineMap (u ⟨i,j⟩) (v ⟨i,j⟩) (1/2 : ℝ) at hmid'
        rw [hmid']
        exact lineMap_mem_segment ℝ _ _ (by norm_num)
      have hx' : x ∈ segment ℝ (u ⟨i',j'⟩) (v ⟨i',j'⟩) := by
        rw [← hHull,← hEq,hHull]
        exact hx
      have hxEnd := P.edges_meet i i' hi ⟨hCh _ hx,hCh _ hx'⟩
      rcases mem_insert_iff.mp hxEnd with hxA | hxB
      · have he : x = lineMap (P.vertex i) (P.vertex (i+1)) (0 : ℝ) := by rwa [lineMap_apply_zero]
        exact (ht.1.ne' (lineMap_injective ℝ (P.vertex_ne_succ i) he)).elim
      · have he : x = lineMap (P.vertex i) (P.vertex (i+1)) (1 : ℝ) := by
          rwa [lineMap_apply_one,← mem_singleton_iff]
        exact (ht.2.ne (lineMap_injective ℝ (P.vertex_ne_succ i) he)).elim
  have hMatch {a b : Plane} (hab : a ≠ b) (hK : ({a,b} : Finset Plane) ∈ K.faces)
      {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hxf : lineMap a b t ∈ frontier K.space) :
      ∃ f, ({a,b} : Finset Plane) = η f := by
    have hP : lineMap a b t ∈ P.carrier := hFrontier ▸ hxf
    obtain ⟨i,hi⟩ := mem_iUnion.mp hP
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hCover i ▸ hi)
    let f : Σ i, Fin (n i) := ⟨i,j⟩
    have hH : lineMap a b t ∈ convexHull ℝ (η f : Set Plane) := hHull f ▸ hj
    have hsub := edge_pair_from_interior_inter K hab hK (hEdge i j) ht hH
    exact ⟨f,Finset.eq_of_subset_of_card_le hsub
      (le_of_eq ((Finset.card_pair (hUV f)).trans (Finset.card_pair hab).symm))⟩
  have hSurjective : Surjective edge := by
    intro s
    obtain ⟨a,b,hab,hs⟩ := Finset.card_eq_two.mp s.property.2.1
    have hK : ({a,b} : Finset Plane) ∈ K.faces := hs ▸ s.property.1
    have ht : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have hSeg : lineMap a b (1/2 : ℝ) ∈ convexHull ℝ (s.val : Set Plane) := by
      rw [hs,Finset.coe_insert,Finset.coe_singleton,convexHull_pair]
      exact lineMap_mem_segment ℝ a b (Ioo_subset_Icc_self ht)
    obtain ⟨f,hf⟩ := hMatch hab hK ht (s.property.2.2 hSeg)
    exact ⟨f,Subtype.ext (hf.symm.trans hs.symm)⟩
  refine ⟨Equiv.ofBijective edge ⟨hInjective,hSurjective⟩,fun _ ↦ rfl,?_⟩
  rintro s hs _ ⟨a,b,hab,he,t,ht,hf⟩
  obtain ⟨f,heq⟩ := hMatch hab (he ▸ hs) ht hf
  exact (he.trans heq).symm ▸ hFront f

/-- Combine the actual core and collar side labels. The core-boundary
occurrence and the lower collar occurrence become the two incidences
of a single interior chord. The upper collar sides are the only
remaining boundary labels. The collar diagonals and normal edges retain
their internal occurrence indices. -/
@[expose] public def meshCollarSidePairing
    {Core IE BE Chord : Type*}
    (core : (Core × Fin 3) ≃ ((IE × Fin 2) ⊕ BE)) (refined : Chord ≃ BE)
    (next : Equiv.Perm Chord) :
    ((Core ⊕ (Chord × Bool)) × Fin 3) ≃ (((IE ⊕ ((Chord ⊕ Chord) ⊕ Chord)) × Fin 2) ⊕ Chord) :=
  let e := (Equiv.sumProdDistrib Core (Chord × Bool) (Fin 3)).trans
    (Equiv.sumCongr core (periodicCollarSidePairing next))
  e.trans
  { toFun := fun
      | .inl (.inl (i,k)) => .inl (.inl i,k)
      | .inl (.inr b) => .inl (.inr (.inr (refined.symm b)),0)
      | .inr (.inl (i,k)) => .inl (.inr (.inl i),k)
      | .inr (.inr (f,false)) => .inl (.inr (.inr f),1)
      | .inr (.inr (f,true)) => .inr f
    invFun := fun
      | .inl (.inl i,k) => .inl (.inl (i,k))
      | .inl (.inr (.inl i),k) => .inr (.inl (i,k))
      | .inl (.inr (.inr f),k) =>
          if k = 0 then .inl (.inr (refined f)) else .inr (.inr (f,false))
      | .inr f => .inr (.inr (f,true))
    left_inv := by
      rintro ((⟨i,k⟩ | b) | (⟨i,k⟩ | ⟨f,h⟩))
      · rfl
      · simp
      · rfl
      · cases h <;> simp
    right_inv := by
      rintro (⟨i|(i|f),k⟩ | f)
      · rfl
      · rfl
      · fin_cases k <;> simp
      · rfl }

/-- The two sides of the newly glued chord are exactly its native
core-boundary occurrence and its lower collar side. -/
public theorem meshCollarSidePairing_chord_readout
    {Core IE BE Chord : Type*}
    (core : (Core × Fin 3) ≃ ((IE × Fin 2) ⊕ BE)) (refined : Chord ≃ BE)
    (next : Equiv.Perm Chord) (f : Chord) :
    let a := core.symm (Sum.inr (refined f))
    let e := meshCollarSidePairing core refined next
    e.symm (.inl (.inr (.inr f),0)) = (.inl a.1,a.2) ∧
      e.symm (.inl (.inr (.inr f),1)) = (.inr (f,false),0) ∧
      e.symm (.inr f) = (.inr (f,true),0) := by
  intro a e
  exact ⟨rfl,rfl,rfl⟩

/-- A native geometric edge that is in the interior of the core. A
whole-edge frontier test is used, so frontier vertices shared with a
different edge do not enter the boundary-side count. -/
@[expose] public def MeshInteriorEdge {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (K : SimplicialComplex ℝ E) :=
  {s : Finset E // s ∈ K.faces ∧ s.card = 2 ∧ ¬ convexHull ℝ (s : Set E) ⊆ frontier K.space}

/-- The actual local sides of a finite pure native mesh group into two
occurrences for each interior edge and one for each frontier edge.
The inverse bijection reads the actual edge of each returned local side. -/
public theorem exists_planarMeshCoreSidePairing
    (K : SimplicialComplex ℝ (ℝ × ℝ)) [DecidableEq (ℝ × ℝ)] [Finite K.faces]
    (hPure : ∀ s ∈ K.faces, ∃ u ∈ K.faces, s ⊆ u ∧ u.card = 3) :
    ∃ pair : (PlanarMeshFace K × Fin 3) ≃ ((MeshInteriorEdge K × Fin 2) ⊕ MeshFrontierEdge K),
      (∀ i j, planarMeshSideEndpoints K (pair.symm (.inl (i,j))) = i.val) ∧
      ∀ b, planarMeshSideEndpoints K (pair.symm (.inr b)) = b.val := by
  classical
  have hOcc (s : Finset (ℝ × ℝ)) (hs : s ∈ K.faces) (hCard : s.card = 2) :
      Nat.card (PlanarMeshEdgeOccurrence K s) =
        if convexHull ℝ (s : Set (ℝ × ℝ)) ⊆ frontier K.space then 1 else 2 := by
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hCard
    have ht : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have ha : lineMap a b (1/2 : ℝ) ∈ convexHull ℝ (({a,b} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
      rw [Finset.coe_insert,Finset.coe_singleton,convexHull_pair]
      exact lineMap_mem_segment ℝ _ _ (Ioo_subset_Icc_self ht)
    by_cases he : convexHull ℝ (({a,b} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ⊆ frontier K.space
    · rw [ite_eq_left he]
      rcases planarMeshEdgeOccurrence_card_dichotomy K hab hPure hs ht with h | h
      · exact h.2
      · exact ((he ha).2 h.1).elim
    · rw [ite_eq_right he]
      rcases planarMeshEdgeOccurrence_card_dichotomy K hab hPure hs ht with h | h
      · apply (he ?_).elim
        rw [Finset.coe_insert,Finset.coe_singleton,convexHull_pair]
        exact segment_subset_frontier_of_planarMeshEdgeOccurrence_card_one K hab hPure hs h.2
      · exact h.2
  have hInside (i : MeshInteriorEdge K) : Nat.card (PlanarMeshEdgeOccurrence K i.val) = 2 := by
    rw [hOcc i.val i.property.1 i.property.2.1,ite_eq_right i.property.2.2]
  have hBound (b : MeshFrontierEdge K) : Unique (PlanarMeshEdgeOccurrence K b.val) := by
    have h : Nat.card (PlanarMeshEdgeOccurrence K b.val) = 1 := by
      rw [hOcc b.val b.property.1 b.property.2.1,ite_eq_left b.property.2.2]
    obtain ⟨hs,hn⟩ := Nat.card_eq_one_iff_unique.mp h
    exact { default := hn.some, uniq := fun p ↦ hs.elim p hn.some }
  let E (i : MeshInteriorEdge K) : PlanarMeshEdgeOccurrence K i.val ≃ Fin 2 := by
    let : Finite (PlanarMeshEdgeOccurrence K i.val) :=
      Nat.finite_of_card_ne_zero (by rw [hInside]; decide)
    exact Finite.equivFinOfCardEq (hInside i)
  let read : ((MeshInteriorEdge K × Fin 2) ⊕ MeshFrontierEdge K) → (PlanarMeshFace K × Fin 3)
    | .inl (i,j) => ((E i).symm j).val
    | .inr b => (hBound b).default.val
  have readI (i : MeshInteriorEdge K) (j : Fin 2) :
      planarMeshSideEndpoints K (read (.inl (i,j))) = i.val := ((E i).symm j).property
  have readB (b : MeshFrontierEdge K) :
      planarMeshSideEndpoints K (read (.inr b)) = b.val := (hBound b).default.property
  have hReadI : Injective read := by
    rintro (⟨i,j⟩ | b) (⟨i',j'⟩ | b') h
    · have hi : i = i' := Subtype.ext ((readI i j).symm.trans ((congrArg _ h).trans (readI i' j')))
      subst i'
      have hOccEq : (E i).symm j = (E i).symm j' := Subtype.ext h
      rw [(E i).symm.injective hOccEq]
    · have he := (readI i j).symm.trans ((congrArg _ h).trans (readB b'))
      exact (i.property.2.2 (by rw [he]; exact b'.property.2.2)).elim
    · have he := (readB b).symm.trans ((congrArg _ h).trans (readI i' j'))
      exact (i'.property.2.2 (by rw [← he]; exact b.property.2.2)).elim
    · have he := (readB b).symm.trans ((congrArg _ h).trans (readB b'))
      have hb : b = b' := Subtype.ext he
      rw [hb]
  have hReadS : Surjective read := by
    intro s
    let v := planarMeshSideEndpoints K s
    have hv := planarMeshSideEndpoints_mem_faces_card_two K s
    by_cases hf : convexHull ℝ (v : Set (ℝ × ℝ)) ⊆ frontier K.space
    · let b : MeshFrontierEdge K := ⟨v,hv.1,hv.2,hf⟩
      refine ⟨.inr b,?_⟩
      exact congrArg Subtype.val ((hBound b).uniq ⟨s,rfl⟩).symm
    · let i : MeshInteriorEdge K := ⟨v,hv.1,hv.2,hf⟩
      let x : PlanarMeshEdgeOccurrence K i.val := ⟨s,rfl⟩
      refine ⟨.inl (i,E i x),?_⟩
      exact congrArg Subtype.val ((E i).symm_apply_apply x)
  exact ⟨(Equiv.ofBijective read ⟨hReadI,hReadS⟩).symm,readI,readB⟩

/-- Transport a native mesh by an actual continuous linear equivalence.
This changes coordinates without changing its geometric faces or
introducing any new subdivision. -/
@[expose] public def transportMeshToCartesian
    (o : Plane ≃L[ℝ] (ℝ × ℝ)) [DecidableEq (ℝ × ℝ)] (K : SimplicialComplex ℝ Plane) :
    SimplicialComplex ℝ (ℝ × ℝ) := by
  let A := o.toLinearEquiv.toAffineEquiv
  refine { K.toPreAbstractSimplicialComplex.map o with
    indep := ?_
    inter_subset_convexHull := ?_ }
  · rintro _ ⟨t,ht,rfl⟩
    have hp (x : t.image o) : o.symm x.val ∈ t := by
      obtain ⟨v,hv,he⟩ := Finset.mem_image.mp x.property
      rw [← he,o.symm_apply_apply]
      exact hv
    let b : (t.image o) ↪ t :=
      ⟨fun y ↦ ⟨o.symm y.val,hp y⟩,fun y z he ↦ Subtype.ext (o.symm.injective (congrArg Subtype.val he))⟩
    have he := ((K.indep ht).map' A.toAffineMap A.injective).comp_embedding b
    have hf : (fun (x : t.image o) ↦ A.toAffineMap ((b x).val)) = Subtype.val := by
      funext x
      exact o.apply_symm_apply x.val
    exact hf ▸ he
  · rintro _ _ ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
    have heq (v : Finset Plane) :
        convexHull ℝ ((v.image o : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) =
          o '' convexHull ℝ (v : Set Plane) := by
      rw [Finset.coe_image]
      exact (A.toAffineMap.image_convexHull (v : Set Plane)).symm
    rw [heq,heq,← Set.image_inter o.injective]
    have hd :
        (((s.image o ∩ t.image o : Finset (ℝ × ℝ))) : Set (ℝ × ℝ)) =
          o '' ((s : Set Plane) ∩ (t : Set Plane)) := by
      rw [Finset.coe_inter,Finset.coe_image,Finset.coe_image,Set.image_inter o.injective]
    simp only [Finset.coe_inter] at hd
    change o '' (convexHull ℝ (s : Set Plane) ∩ convexHull ℝ (t : Set Plane)) ⊆
      convexHull ℝ ((s.image o : Set (ℝ × ℝ)) ∩ (t.image o : Set (ℝ × ℝ)))
    rw [hd]
    change o '' _ ⊆ convexHull ℝ (A.toAffineMap '' _)
    rw [← A.toAffineMap.image_convexHull]
    exact image_mono (K.inter_subset_convexHull hs ht)

/-- The transported core has exactly the image of the original
closed region. Its true frontier follows by a homeomorphism. -/
public theorem transportMeshToCartesian_space
    (o : Plane ≃L[ℝ] (ℝ × ℝ)) [DecidableEq (ℝ × ℝ)] (K : SimplicialComplex ℝ Plane) :
    (transportMeshToCartesian o K).space = o '' K.space := by
  let A := o.toLinearEquiv.toAffineEquiv
  ext x
  rw [SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨_,⟨s,hs,rfl⟩,hx⟩
    rw [Finset.coe_image] at hx
    change x ∈ convexHull ℝ (A.toAffineMap '' (s : Set Plane)) at hx
    rw [← A.toAffineMap.image_convexHull] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨y,SimplicialComplex.mem_space_iff.mpr ⟨s,hs,hy⟩,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨s,hs,hy⟩ := SimplicialComplex.mem_space_iff.mp hy
    refine ⟨s.image o,⟨s,hs,rfl⟩,?_⟩
    rw [Finset.coe_image]
    change o y ∈ convexHull ℝ (A.toAffineMap '' (s : Set Plane))
    rw [← A.toAffineMap.image_convexHull]
    exact mem_image_of_mem _ hy

/-- Carry the native frontier edge labels, finiteness and purity
through the geometric coordinate transport. -/
public theorem transportMeshToCartesian_frontier_data
    (o : Plane ≃L[ℝ] (ℝ × ℝ)) [DecidableEq (ℝ × ℝ)] (K : SimplicialComplex ℝ Plane)
    (hFin : K.faces.Finite)
    (hPure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3) :
    let J := transportMeshToCartesian o K
    J.faces.Finite ∧ (∀ s ∈ J.faces, ∃ t ∈ J.faces, s ⊆ t ∧ t.card = 3) ∧
      ∃ γ : MeshFrontierEdge K ≃ MeshFrontierEdge J, ∀ s, (γ s).val = s.val.image o := by
  intro J
  let A := o.toLinearEquiv.toAffineEquiv
  have hI : J.faces = (fun s : Finset Plane ↦ s.image o) '' K.faces := rfl
  have hCard (s : Finset Plane) : (s.image o).card = s.card :=
    Finset.card_image_of_injective _ o.injective
  have hHull (s : Finset Plane) :
      convexHull ℝ (s.image o : Set (ℝ × ℝ)) = o '' convexHull ℝ (s : Set Plane) := by
    rw [Finset.coe_image]
    exact (A.toAffineMap.image_convexHull (s : Set Plane)).symm
  have hFro : frontier J.space = o '' frontier K.space := by
    rw [transportMeshToCartesian_space]
    exact (o.toHomeomorph.image_frontier K.space).symm
  have hB (s : Finset Plane) :
      convexHull ℝ (s.image o : Set (ℝ × ℝ)) ⊆ frontier J.space ↔
      convexHull ℝ (s : Set Plane) ⊆ frontier K.space := by
    rw [hHull,hFro]
    exact image_subset_image_iff o.injective
  let γ (s : MeshFrontierEdge K) : MeshFrontierEdge J :=
    ⟨s.val.image o,hI.symm ▸ ⟨s.val,s.property.1,rfl⟩,
      (hCard s.val).trans s.property.2.1,(hB s.val).mpr s.property.2.2⟩
  have hγI : Injective γ := fun _ _ h ↦ Subtype.ext (Finset.image_injective o.injective (congrArg Subtype.val h))
  have hγS : Surjective γ := by
    intro s
    have hs : s.val ∈ (fun t : Finset Plane ↦ t.image o) '' K.faces :=
      (congrArg (fun T : Set (Finset (ℝ × ℝ)) ↦ s.val ∈ T) hI).mp s.property.1
    obtain ⟨t,ht,he⟩ := hs
    change t.image o = s.val at he
    have ht2 : t.card = 2 := by
      rw [← hCard t,he]
      exact s.property.2.1
    have htB := (hB t).mp (by rw [he]; exact s.property.2.2)
    exact ⟨⟨t,ht,ht2,htB⟩,Subtype.ext he⟩
  refine ⟨hI.symm ▸ hFin.image _,?_,Equiv.ofBijective γ ⟨hγI,hγS⟩,fun _ ↦ rfl⟩
  intro s hs
  rw [hI] at hs
  obtain ⟨t,ht,he⟩ := hs
  obtain ⟨u,hu,htu,huc⟩ := hPure t ht
  exact ⟨u.image o,hI.symm ▸ ⟨u,hu,rfl⟩,he ▸ Finset.image_subset_image htu,(hCard u).trans huc⟩

/-- Ordered native path readout from the actual unordered chord endpoints. -/
public theorem planarMeshSidePath_or_eq_reverse_of_endpoints
    (K : SimplicialComplex ℝ (ℝ × ℝ)) [DecidableEq (ℝ × ℝ)]
    (s : PlanarMeshFace K × Fin 3) {a b : ℝ × ℝ}
    (h : planarMeshSideEndpoints K s = {a,b}) :
    (∀ t, planarMeshSidePath K s t = lineMap a b t) ∨
      ∀ t, planarMeshSidePath K s t = lineMap a b (1-t) := by
  let v := planarMeshPositiveVertices K s.1
  have he : ({(v s.2).val,(v (finRotate 3 s.2)).val} : Finset (ℝ × ℝ)) = {a,b} := h
  have hx : (v s.2).val ∈ ({a,b} : Finset (ℝ × ℝ)) :=
    he ▸ Finset.mem_insert_self _ _
  have hxy : (v s.2).val ≠ (v (finRotate 3 s.2)).val := by
    intro hEq
    have hIdx := v.injective (Subtype.ext hEq)
    exact (show ∀ i : Fin 3, i ≠ finRotate 3 i by decide) s.2 hIdx
  have hy : (v (finRotate 3 s.2)).val ∈ ({a,b} : Finset (ℝ × ℝ)) :=
    he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hFormula (t : ℝ) : planarMeshSidePath K s t =
      lineMap (v s.2).val (v (finRotate 3 s.2)).val t :=
    planarMeshTriangle_coordinateTriangleEdge (fun i ↦ (v i).val) s.2 t
  rcases Finset.mem_insert.mp hx with ha | hb
  · have hB : (v (finRotate 3 s.2)).val = b := by
      rcases Finset.mem_insert.mp hy with ha' | hb
      · exact (hxy (ha.trans ha'.symm)).elim
      · exact Finset.mem_singleton.mp hb
    exact Or.inl fun t ↦ by rw [hFormula,ha,hB]
  · have hb := Finset.mem_singleton.mp hb
    have hA : (v (finRotate 3 s.2)).val = a := by
      rcases Finset.mem_insert.mp hy with ha | hb'
      · exact ha
      · exact (hxy (hb.trans (Finset.mem_singleton.mp hb').symm)).elim
    exact Or.inr fun t ↦ by rw [hFormula,hb,hA,lineMap_apply_one_sub]

/-- The two indexed occurrences of a native interior edge have reversed paths. -/
public theorem planarMeshCoreSidePairing_paths_reverse
    (K : SimplicialComplex ℝ (ℝ × ℝ)) [DecidableEq (ℝ × ℝ)]
    (pair : (PlanarMeshFace K × Fin 3) ≃ ((MeshInteriorEdge K × Fin 2) ⊕ MeshFrontierEdge K))
    (h : ∀ i j, planarMeshSideEndpoints K (pair.symm (.inl (i,j))) = i.val)
    (i : MeshInteriorEdge K) (t : ℝ) :
    planarMeshSidePath K (pair.symm (.inl (i,0))) t =
      planarMeshSidePath K (pair.symm (.inl (i,1))) (1-t) := by
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp i.property.2.1
  let p : PlanarMeshEdgeOccurrence K {a,b} := ⟨pair.symm (.inl (i,0)),(h i 0).trans he⟩
  let q : PlanarMeshEdgeOccurrence K {a,b} := ⟨pair.symm (.inl (i,1)),(h i 1).trans he⟩
  have hne : p ≠ q := by
    intro hpq
    have hPair := pair.symm.injective (congrArg (fun z : PlanarMeshEdgeOccurrence K {a,b} ↦ z.val) hpq)
    exact (show (0 : Fin 2) ≠ 1 by decide) (congrArg Prod.snd (Sum.inl.inj hPair))
  exact planarMeshEdgeOccurrence_sidePath_reverse K hab hne t

/-- The finite triangles of the actual native core and the two
collar triangles per refined chord have one common side-occurrence
partition. In the core coordinates the seam endpoints are exactly
the transported geometric chord endpoints. -/
public theorem exists_refined_meshCollarSidePairing
    {m : ℕ} (o : Plane ≃L[ℝ] (ℝ × ℝ)) [DecidableEq Plane] [DecidableEq (ℝ × ℝ)]
    (P : Schoenflies.PrePolygon m) (K : SimplicialComplex ℝ Plane)
    (hFin : K.faces.Finite) (hPure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (hFrontier : frontier K.space = P.carrier)
    (n : ZMod (m+3) → ℕ) (hn : ∀ i, 0 < n i) (p : ∀ i, Fin (n i+1) → ℝ)
    (hp : ∀ i, StrictMono (p i)) (hp₀ : ∀ i, p i 0 = 0) (hp₁ : ∀ i, p i (Fin.last (n i)) = 1)
    (hEdge : ∀ (i : ZMod (m+3)) (j : Fin (n i)),
      ({lineMap (P.vertex i) (P.vertex (i+1)) (p i j.castSucc),
        lineMap (P.vertex i) (P.vertex (i+1)) (p i j.succ)} : Finset Plane) ∈ K.faces)
    (hCover : ∀ i, P.edge i = ⋃ j : Fin (n i),
      segment ℝ (lineMap (P.vertex i) (P.vertex (i+1)) (p i j.castSucc))
        (lineMap (P.vertex i) (P.vertex (i+1)) (p i j.succ))) :
    let J := transportMeshToCartesian o K
    let Chord := Σ i : ZMod (m+3), Fin (n i)
    let u (f : Chord) := lineMap (P.vertex f.1) (P.vertex (f.1+1)) (p f.1 f.2.castSucc)
    let v (f : Chord) := lineMap (P.vertex f.1) (P.vertex (f.1+1)) (p f.1 f.2.succ)
    let next := polygonRefinedChordSuccessor n hn
    Finite (PlanarMeshFace J) ∧ Finite (MeshInteriorEdge J) ∧
      ∃ pair : ((PlanarMeshFace J ⊕ (Chord × Bool)) × Fin 3) ≃
          (((MeshInteriorEdge J ⊕ ((Chord ⊕ Chord) ⊕ Chord)) × Fin 2) ⊕ Chord),
        (∀ f, v f = u (next f)) ∧
        (∀ i j, ∃ a : PlanarMeshFace J × Fin 3,
          pair.symm (.inl (.inl i,j)) = (.inl a.1,a.2) ∧
          planarMeshSideEndpoints J a = i.val) ∧
        ∀ f, ∃ a : PlanarMeshFace J × Fin 3,
          pair.symm (.inl (.inr (.inr f),0)) = (.inl a.1,a.2) ∧
          planarMeshSideEndpoints J a = {o (u f),o (v f)} ∧
          pair.symm (.inl (.inr (.inr f),1)) = (.inr (f,false),0) ∧
          pair.symm (.inr f) = (.inr (f,true),0) := by
  intro J Chord u v next
  obtain ⟨β,hβ,-⟩ := exists_refined_polygon_boundary_edge_equiv P K hFrontier n p hp hp₀ hp₁ hEdge hCover
  obtain ⟨hJFin,hJPure,γ,hγ⟩ := transportMeshToCartesian_frontier_data o K hFin hPure
  let : Finite J.faces := hJFin
  let refined := β.trans γ
  obtain ⟨core,hCoreI,hCoreB⟩ := exists_planarMeshCoreSidePairing J hJPure
  have hNext : ∀ f, v f = u (next f) :=
    (polygonRefinedChordSuccessor_geometry P.vertex n hn p hp₀ hp₁).1
  let e := meshCollarSidePairing core refined next
  have hFaces : Finite (PlanarMeshFace J) := Finite.of_injective
    (fun s : PlanarMeshFace J ↦ (⟨s.val,s.property.1⟩ : J.faces))
    (fun _ _ he ↦ Subtype.ext (congrArg (fun z : J.faces ↦ z.val) he))
  have hInterior : Finite (MeshInteriorEdge J) := Finite.of_injective
    (fun s : MeshInteriorEdge J ↦ (⟨s.val,s.property.1⟩ : J.faces))
    (fun _ _ he ↦ Subtype.ext (congrArg (fun z : J.faces ↦ z.val) he))
  refine ⟨hFaces,hInterior,e,hNext,?_,?_⟩
  · intro i j
    exact ⟨core.symm (.inl (i,j)),rfl,hCoreI i j⟩
  · intro f
    have hcLabels : (refined f).val = {o (u f),o (v f)} := by
      change (γ (β f)).val = _
      rw [hγ,hβ]
      simp [u,v]
    obtain ⟨h0,h1,h2⟩ := meshCollarSidePairing_chord_readout core refined next f
    exact ⟨core.symm (.inr (refined f)),h0,(hCoreB _).trans hcLabels,h1,h2⟩

end LeanGeometry.Ilmanen1995
