module

public import LeanGeometry.Ilmanen1995.TriangleFlagComplex
import Mathlib.Tactic.Abel

/-! # Singular Euler characteristic of the triangle flag realization -/

namespace LeanGeometry.Ilmanen1995.TriangleFlagIncidence

open Function Geometry Set

variable {V E T : Type*} (C : TriangleFlagIncidence V E T)

local notation "L" => V ⊕ (E ⊕ T)
local notation "Flag" => T × (Fin 3 × Bool)
local notation "FlagEdge" => (E × Bool) ⊕ ((T × Fin 3) ⊕ (T × Fin 3))
local notation "Pt" => L → ℝ

open scoped Classical in
/-- The three geometric types of edges in the flag complex: corner–midpoint,
corner–center, and midpoint–center. A physical midpoint remembers its own
edge label even when another edge has the same pair of endpoints. -/
@[expose] public noncomputable def flagEdgeLabels : FlagEdge → Finset L
  | .inl (e,b) => {.inl (C.endpoint e b),.inr (.inl e)}
  | .inr (.inl (t,j)) => {.inl (C.vertex t j),.inr (.inr t)}
  | .inr (.inr (t,j)) => {.inr (.inl (C.edge t j)),.inr (.inr t)}

private theorem flagEdgeLabels_card (p : FlagEdge) : (C.flagEdgeLabels p).card = 2 := by
  classical
  rcases p with ⟨e,b⟩ | ⟨t,j⟩ | ⟨t,j⟩ <;> simp [flagEdgeLabels, Finset.card_insert_of_notMem]

private theorem endpoint_eq_local_of_bool (t : T) (j : Fin 3) (b : Bool) :
    ∃ c : Bool, C.localEndpoint (t,j,c) = C.endpoint (C.edge t j) b := by
  have h : C.endpoint (C.edge t j) b ∈ ({C.vertex t j,C.vertex t (finRotate 3 j)} : Set V) := by
    rw [C.sideEndpoints]
    cases b <;> simp
  rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using h :
    C.endpoint (C.edge t j) b = C.vertex t j ∨
      C.endpoint (C.edge t j) b = C.vertex t (finRotate 3 j)) with h | h
  · exact ⟨false,h.symm⟩
  · exact ⟨true,h.symm⟩

private theorem local_eq_endpoint (p : Flag) :
    ∃ b : Bool, C.localEndpoint p = C.endpoint (C.edge p.1 p.2.1) b := by
  obtain ⟨t,j,c⟩ := p
  have h : C.localEndpoint (t,j,c) ∈
      ({C.endpoint (C.edge t j) false,C.endpoint (C.edge t j) true} : Set V) := by
    rw [← C.sideEndpoints]
    cases c <;> simp [localEndpoint]
  rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using h :
    C.localEndpoint (t,j,c) = C.endpoint (C.edge t j) false ∨
      C.localEndpoint (t,j,c) = C.endpoint (C.edge t j) true) with h | h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

private theorem flagEdgeLabels_subset (a : FlagEdge) :
    ∃ b : Flag, C.flagEdgeLabels a ⊆ C.flagLabels b := by
  classical
  rcases a with ⟨e,b⟩ | ⟨t,j⟩ | ⟨t,j⟩
  · obtain ⟨⟨t,j⟩,he⟩ := C.edge_surjective e
    change C.edge t j = e at he
    subst e
    obtain ⟨c,hc⟩ := C.endpoint_eq_local_of_bool t j b
    refine ⟨(t,j,c),?_⟩
    simp [flagEdgeLabels,flagLabels,hc]
  · exact ⟨(t,j,false),by simp [flagEdgeLabels,flagLabels,localEndpoint]⟩
  · exact ⟨(t,j,false),by simp [flagEdgeLabels,flagLabels]⟩

private theorem flagEdgeLabels_injective : Injective C.flagEdgeLabels := by
  classical
  rintro (⟨e,b⟩ | ⟨t,j⟩ | ⟨t,j⟩) (⟨e',b'⟩ | ⟨t',j'⟩ | ⟨t',j'⟩) h
  · have he : (.inr (.inl e) : L) ∈ C.flagEdgeLabels (.inl (e',b')) :=
      h ▸ (by simp [flagEdgeLabels] : (.inr (.inl e) : L) ∈ C.flagEdgeLabels (.inl (e,b)))
    have hb : (.inl (C.endpoint e b) : L) ∈ C.flagEdgeLabels (.inl (e',b')) :=
      h ▸ (by simp [flagEdgeLabels] : (.inl (C.endpoint e b) : L) ∈ C.flagEdgeLabels (.inl (e,b)))
    simp only [flagEdgeLabels,Finset.mem_insert,Finset.mem_singleton,Sum.inr_ne_inl,Sum.inl_ne_inr,
      Sum.inr.injEq,Sum.inl.injEq,false_or,or_false] at he hb
    subst e'
    rw [C.endpoint_injective e hb]
  · have h' : (.inr (.inl e) : L) ∈ C.flagEdgeLabels (.inr (.inl (t',j'))) :=
      h ▸ (by simp [flagEdgeLabels] : (.inr (.inl e) : L) ∈ C.flagEdgeLabels (.inl (e,b)))
    simp [flagEdgeLabels] at h'
  · have h' : (.inl (C.endpoint e b) : L) ∈ C.flagEdgeLabels (.inr (.inr (t',j'))) :=
      h ▸ (by simp [flagEdgeLabels] : (.inl (C.endpoint e b) : L) ∈ C.flagEdgeLabels (.inl (e,b)))
    simp [flagEdgeLabels] at h'
  · have h' : (.inr (.inr t) : L) ∈ C.flagEdgeLabels (.inl (e',b')) :=
      h ▸ (by simp [flagEdgeLabels] : (.inr (.inr t) : L) ∈ C.flagEdgeLabels (.inr (.inl (t,j))))
    simp [flagEdgeLabels] at h'
  · have ht : (.inr (.inr t) : L) ∈ C.flagEdgeLabels (.inr (.inl (t',j'))) :=
      h ▸ (by simp [flagEdgeLabels] : (.inr (.inr t) : L) ∈ C.flagEdgeLabels (.inr (.inl (t,j))))
    have hj : (.inl (C.vertex t j) : L) ∈ C.flagEdgeLabels (.inr (.inl (t',j'))) :=
      h ▸ (by simp [flagEdgeLabels] : (.inl (C.vertex t j) : L) ∈ C.flagEdgeLabels (.inr (.inl (t,j))))
    simp [flagEdgeLabels] at ht hj
    subst t'
    rw [C.vertex_injective t hj]
  · have h' : (.inl (C.vertex t j) : L) ∈ C.flagEdgeLabels (.inr (.inr (t',j'))) :=
      h ▸ (by simp [flagEdgeLabels] : (.inl (C.vertex t j) : L) ∈ C.flagEdgeLabels (.inr (.inl (t,j))))
    simp [flagEdgeLabels] at h'
  · have h' : (.inr (.inr t) : L) ∈ C.flagEdgeLabels (.inl (e',b')) :=
      h ▸ (by simp [flagEdgeLabels] : (.inr (.inr t) : L) ∈ C.flagEdgeLabels (.inr (.inr (t,j))))
    simp [flagEdgeLabels] at h'
  · have h' : (.inr (.inl (C.edge t j)) : L) ∈ C.flagEdgeLabels (.inr (.inl (t',j'))) :=
      h ▸ (by simp [flagEdgeLabels] : (.inr (.inl (C.edge t j)) : L) ∈ C.flagEdgeLabels (.inr (.inr (t,j))))
    simp [flagEdgeLabels] at h'
  · have ht : (.inr (.inr t) : L) ∈ C.flagEdgeLabels (.inr (.inr (t',j'))) :=
      h ▸ (by simp [flagEdgeLabels] : (.inr (.inr t) : L) ∈ C.flagEdgeLabels (.inr (.inr (t,j))))
    have hj : (.inr (.inl (C.edge t j)) : L) ∈ C.flagEdgeLabels (.inr (.inr (t',j'))) :=
      h ▸ (by simp [flagEdgeLabels] : (.inr (.inl (C.edge t j)) : L) ∈ C.flagEdgeLabels (.inr (.inr (t,j))))
    simp [flagEdgeLabels] at ht hj
    subst t'
    rw [C.edge_injective t hj]

private theorem flagLabels_injective : Injective C.flagLabels := by
  classical
  rintro ⟨t,j,b⟩ ⟨t',j',b'⟩ h
  have ht : (.inr (.inr t) : L) ∈ C.flagLabels (t',j',b') :=
    h ▸ (by simp [flagLabels] : (.inr (.inr t) : L) ∈ C.flagLabels (t,j,b))
  have hj : (.inr (.inl (C.edge t j)) : L) ∈ C.flagLabels (t',j',b') :=
    h ▸ (by simp [flagLabels] : (.inr (.inl (C.edge t j)) : L) ∈ C.flagLabels (t,j,b))
  have hb : (.inl (C.localEndpoint (t,j,b)) : L) ∈ C.flagLabels (t',j',b') :=
    h ▸ (by simp [flagLabels] : (.inl (C.localEndpoint (t,j,b)) : L) ∈ C.flagLabels (t,j,b))
  simp [flagLabels] at ht hj hb
  subst t'
  have hj' := C.edge_injective t hj
  subst j'
  have hne : j ≠ finRotate 3 j := by
    exact (show ∀ i : Fin 3, i ≠ finRotate 3 i by decide) j
  have he := C.vertex_injective t hb
  change (if b then finRotate 3 j else j) = (if b' then finRotate 3 j else j) at he
  cases b <;> cases b' <;> simp_all

private theorem exists_flagEdgeLabels_eq {s : Finset L} {p : Flag}
    (hs : s ⊆ C.flagLabels p) (h2 : s.card = 2) :
    ∃ a : FlagEdge, C.flagEdgeLabels a = s := by
  classical
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp h2
  have hx := hs (Finset.mem_insert_self x {y})
  have hy := hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  rcases p with ⟨t,j,b⟩
  simp only [flagLabels,Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals try exact (hxy rfl).elim
  · obtain ⟨c,hc⟩ := C.local_eq_endpoint (t,j,b)
    exact ⟨.inl (C.edge t j,c),by simp [flagEdgeLabels,← hc]⟩
  · exact ⟨.inr (.inl (t,if b then finRotate 3 j else j)),by simp [flagEdgeLabels,localEndpoint]⟩
  · obtain ⟨c,hc⟩ := C.local_eq_endpoint (t,j,b)
    exact ⟨.inl (C.edge t j,c),by simp [flagEdgeLabels,← hc,Finset.pair_comm]⟩
  · exact ⟨.inr (.inr (t,j)),rfl⟩
  · exact ⟨.inr (.inl (t,if b then finRotate 3 j else j)),
      by simp [flagEdgeLabels,localEndpoint,Finset.pair_comm]⟩
  · exact ⟨.inr (.inr (t,j)),by simp [flagEdgeLabels,Finset.pair_comm]⟩

private theorem exists_singleton_subset (u : L) : ∃ p : Flag, {u} ⊆ C.flagLabels p := by
  classical
  rcases u with v | e | t
  · obtain ⟨⟨t,j⟩,h⟩ := C.vertex_surjective v
    exact ⟨(t,j,false),by simp [flagLabels,localEndpoint,h.symm]⟩
  · obtain ⟨⟨t,j⟩,h⟩ := C.edge_surjective e
    exact ⟨(t,j,false),by simp [flagLabels,h.symm]⟩
  · exact ⟨(t,0,false),by simp [flagLabels]⟩

variable [Fintype V] [Fintype E] [Fintype T]

private theorem exists_flagPreimage {s : Finset Pt} (hs : s ∈ C.complex.faces) :
    ∃ (t : Finset L) (p : Flag), t ⊆ C.flagLabels p ∧ t.map labelPoint = s := by
  classical
  obtain ⟨_,p,hp⟩ := (C.mem_complex_faces s).mp hs
  change s ⊆ (C.flagLabels p).map labelPoint at hp
  rw [Finset.map_eq_image] at hp
  obtain ⟨t,ht,he⟩ := Finset.subset_image_iff.mp hp
  exact ⟨t,p,ht,(Finset.map_eq_image _ _).trans he⟩

private theorem map_mem_complex_of_subset {s : Finset L} {p : Flag}
    (hn : s.Nonempty) (hs : s ⊆ C.flagLabels p) :
    s.map labelPoint ∈ C.complex.faces :=
  (C.mem_complex_faces _).mpr ⟨hn.map,p,Finset.map_subset_map.mpr hs⟩

/-- The vertices of the genuine geometric flag complex are the old
vertices, one midpoint per edge, and one center per triangle. -/
public noncomputable def flagVerticesEquiv :
    L ≃ ↥(geometricFacesOfCard C.complex 1) := by
  classical
  let g (v : L) : ↥(geometricFacesOfCard C.complex 1) :=
    ⟨({v} : Finset L).map labelPoint,mem_geometricFacesOfCard.mpr
      ⟨by obtain ⟨p,hp⟩ := C.exists_singleton_subset v
          exact C.map_mem_complex_of_subset (Finset.singleton_nonempty v) hp,
        by simp⟩⟩
  apply Equiv.ofBijective g
  refine ⟨fun a b h ↦ Finset.singleton_injective
    (Finset.map_injective labelPoint (congrArg Subtype.val h)),?_⟩
  intro s
  obtain ⟨hs1,hs2⟩ := mem_geometricFacesOfCard.mp s.property
  obtain ⟨t,_,_,he⟩ := C.exists_flagPreimage (s := s.val) hs1
  rw [← he,Finset.card_map] at hs2
  obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp hs2
  exact ⟨x,Subtype.ext he⟩

/-- Each geometric one-simplex is exactly one corner–midpoint,
corner–center or midpoint–center edge. -/
public noncomputable def flagEdgesEquiv :
    FlagEdge ≃ ↥(geometricFacesOfCard C.complex 2) := by
  classical
  let g (a : FlagEdge) : ↥(geometricFacesOfCard C.complex 2) :=
    ⟨(C.flagEdgeLabels a).map labelPoint,mem_geometricFacesOfCard.mpr
      ⟨by obtain ⟨p,hp⟩ := C.flagEdgeLabels_subset a
          exact C.map_mem_complex_of_subset (Finset.card_pos.mp (by rw [C.flagEdgeLabels_card]; decide)) hp,
        by rw [Finset.card_map,C.flagEdgeLabels_card]⟩⟩
  apply Equiv.ofBijective g
  refine ⟨fun a b h ↦ C.flagEdgeLabels_injective
    (Finset.map_injective labelPoint (congrArg Subtype.val h)),?_⟩
  intro s
  obtain ⟨hs1,hs2⟩ := mem_geometricFacesOfCard.mp s.property
  obtain ⟨t,p,hp,he⟩ := C.exists_flagPreimage (s := s.val) hs1
  rw [← he,Finset.card_map] at hs2
  obtain ⟨a,ha⟩ := C.exists_flagEdgeLabels_eq hp hs2
  exact ⟨a,Subtype.ext ((congrArg (Finset.map labelPoint) ha).trans he)⟩

/-- Exactly the six vertex-edge-face flags of each coarse triangle
appear as its full-dimensional geometric simplices. -/
public noncomputable def flagTrianglesEquiv :
    Flag ≃ ↥(geometricFacesOfCard C.complex 3) := by
  classical
  let g (p : Flag) : ↥(geometricFacesOfCard C.complex 3) :=
    ⟨C.flagFace p,mem_geometricFacesOfCard.mpr
      ⟨C.flagFace_mem_complex p,by rw [flagFace,Finset.card_map,C.flagLabels_card]⟩⟩
  apply Equiv.ofBijective g
  refine ⟨fun a b h ↦ C.flagLabels_injective
    (Finset.map_injective labelPoint (congrArg Subtype.val h)),?_⟩
  intro s
  obtain ⟨hs1,hs2⟩ := mem_geometricFacesOfCard.mp s.property
  obtain ⟨_,p,hp⟩ := (C.mem_complex_faces s.val).mp hs1
  have he := Finset.eq_of_subset_of_card_le hp
    (show (C.flagFace p).card ≤ s.val.card by rw [flagFace,Finset.card_map,C.flagLabels_card,hs2])
  exact ⟨p,Subtype.ext he.symm⟩

/-- The actual finite geometric complex has the same Euler count as
the coarse physical triangle incidence. -/
public theorem geometricSurfaceEuler_eq_cell_count :
    geometricSurfaceEuler C.complex = (Nat.card V : ℤ) - Nat.card E + Nat.card T := by
  have h1 := Nat.card_congr C.flagVerticesEquiv
  have h2 := Nat.card_congr C.flagEdgesEquiv
  have h3 := Nat.card_congr C.flagTrianglesEquiv
  have hBool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; decide
  simp only [Nat.card_sum,Nat.card_prod,Nat.card_fin,hBool] at h1 h2 h3
  simp only [geometricSurfaceEuler,← Fintype.card_coe,← Nat.card_eq_fintype_card,← h1,← h2,← h3]
  push_cast
  ring

/-- Singular homology of the flag realization computes the original
vertex-minus-edge-plus-triangle count. No orientation is required. -/
public theorem materialEulerCharacteristic_flagComplex :
    materialEulerCharacteristic C.complex.space = (Nat.card V : ℤ) - Nat.card E + Nat.card T := by
  classical
  exact (materialEulerCharacteristic_geometricSpace_eq_geometricSurfaceEuler C.complex
    (fun _ ↦ C.complex_face_card_le)).trans C.geometricSurfaceEuler_eq_cell_count

end LeanGeometry.Ilmanen1995.TriangleFlagIncidence
