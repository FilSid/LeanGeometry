module

public import LeanGeometry.Ilmanen1995.MaterialFinalFaces

/-! # Material projections of local cut-face banks -/

namespace LeanGeometry.Ilmanen1995

open Function Set Topology

/-- The separate open pieces of one actual material face in a neighborhood.
A boundary point in two bank closures gives two separate tagged points. -/
public structure MaterialFaceLocalBanks {M : Type*} [TopologicalSpace M]
    (A : Set M) (x : M) (ι : Type*) where
  window : Set M
  isOpen_window : IsOpen window
  mem_window : x ∈ window
  bank : ι → Set M
  open_bank : ∀ j, IsOpen (bank j)
  connected_bank : ∀ j, IsConnected (bank j)
  disjoint_bank : Pairwise (Disjoint on bank)
  union_bank : (⋃ j, bank j) = window ∩ A

namespace MaterialFaceLocalBanks

variable {M ι X : Type*} [TopologicalSpace M] {A : Set M} {x : M}

/-- Pull actual banks expressed in coordinates back through the physical
chart. Chart injectivity is used on all banks and on the whole face. -/
public def ofChart [TopologicalSpace X] (e : OpenPartialHomeomorph M X)
    (hAS : A ⊆ e.source) (hxS : x ∈ e.source)
    (B : MaterialFaceLocalBanks (e '' A) (e x) ι) (hWT : B.window ⊆ e.target) :
    MaterialFaceLocalBanks A x ι := by
  have hBT (j : ι) : B.bank j ⊆ e.target :=
    (subset_iUnion B.bank j).trans (B.union_bank.symm ▸ inter_subset_left.trans hWT)
  refine ⟨e.symm '' B.window,e.symm.isOpen_image_of_subset_source B.isOpen_window hWT,
    ⟨e x,B.mem_window,e.left_inv hxS⟩,fun j ↦ e.symm '' B.bank j,
    fun j ↦ e.symm.isOpen_image_of_subset_source (B.open_bank j) (hBT j),
    fun j ↦ (B.connected_bank j).image _ (e.continuousOn_symm.mono (hBT j)),?_,?_⟩
  · intro i j hij
    refine disjoint_left.mpr ?_
    rintro y ⟨p,hp,hpY⟩ ⟨q,hq,hqY⟩
    have hpq : p = q := e.symm.injOn (hBT i hp) (hBT j hq) (hpY.trans hqY.symm)
    exact disjoint_left.mp (B.disjoint_bank hij) hp (hpq.symm ▸ hq)
  · rw [← image_iUnion,B.union_bank]
    ext y
    constructor
    · rintro ⟨z,⟨hz,p,hp,hpz⟩,hzy⟩
      refine ⟨⟨z,hz,hzy⟩,?_⟩
      rw [← hzy,← hpz,e.left_inv (hAS hp)]
      exact hp
    · rintro ⟨⟨z,hz,hzy⟩,hy⟩
      exact ⟨z,⟨hz,y,hy,hzy ▸ e.right_inv (hWT hz)⟩,hzy⟩

variable (B : MaterialFaceLocalBanks A x ι)

/-- Each open bank is a connected component of the actual windowed face. -/
public theorem connectedComponentIn_window_eq_bank (j : ι) {y : M} (hy : y ∈ B.bank j) :
    connectedComponentIn (B.window ∩ A) y = B.bank j := by
  have hSub := B.union_bank ▸ subset_iUnion B.bank j
  refine subset_antisymm ?_ ((B.connected_bank j).isPreconnected.subset_connectedComponentIn hy hSub)
  let R := ⋃ k : {k : ι // k ≠ j}, B.bank k.val
  have hR : IsOpen R := isOpen_iUnion fun k ↦ B.open_bank k.val
  have hDis : Disjoint (B.bank j) R := by
    refine disjoint_left.mpr ?_
    intro z hz hRz
    obtain ⟨k,hk⟩ := mem_iUnion.mp hRz
    exact disjoint_left.mp (B.disjoint_bank (Ne.symm k.property)) hz hk
  have hCov : B.window ∩ A ⊆ B.bank j ∪ R := by
    intro z hz
    obtain ⟨k,hk⟩ := mem_iUnion.mp (B.union_bank.symm ▸ hz)
    by_cases hkJ : k = j
    · exact Or.inl (hkJ ▸ hk)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k,hkJ⟩,hk⟩)
  rcases isPreconnected_connectedComponentIn.subset_or_subset (B.open_bank j) hR hDis
      ((connectedComponentIn_subset _ _).trans hCov) with h | h
  · exact h
  · exact (disjoint_left.mp hDis hy (h (mem_connectedComponentIn (hSub hy)))).elim

/-- In the open face a bank closure projects bijectively back to that
same bank. Repeated boundary occurrences do not create an overlap in
the graph complement. -/
public theorem closure_bank_inter_window_face (i : ι) :
    closure (B.bank i) ∩ (B.window ∩ A) = B.bank i := by
  refine subset_antisymm ?_ (subset_inter subset_closure (B.union_bank ▸ subset_iUnion B.bank i))
  rintro y ⟨hy,hIn⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp (B.union_bank.symm ▸ hIn)
  by_cases hij : i = j
  · exact hij.symm ▸ hj
  · obtain ⟨z,hzJ,hzI⟩ := mem_closure_iff.mp hy _ (B.open_bank j) hj
    exact (disjoint_left.mp (B.disjoint_bank hij) hzI hzJ).elim

/-- The closed local banks cover precisely the physical face closure
inside the common window. -/
public theorem iUnion_closure_bank_inter_window [Finite ι] :
    (⋃ j, closure (B.bank j)) ∩ B.window = closure A ∩ B.window := by
  rw [← closure_iUnion_of_finite, B.union_bank]
  exact subset_antisymm (inter_subset_inter_left _ (closure_mono inter_subset_right))
    (subset_inter (fun _ h ↦ B.isOpen_window.inter_closure ⟨h.2,h.1⟩) inter_subset_right)

/-- Two distinct closed banks that touch inside the physical window
touch on the material frontier of the face. -/
public theorem inter_closure_bank_subset_frontier (hA : IsOpen A) {i j : ι} (hij : i ≠ j) :
    closure (B.bank i) ∩ closure (B.bank j) ∩ B.window ⊆ frontier A := by
  rw [hA.frontier_eq]
  rintro y ⟨⟨hi,hj⟩,hW⟩
  refine ⟨closure_mono ((B.union_bank ▸ subset_iUnion B.bank i).trans inter_subset_right) hi,?_⟩
  intro hFace
  have hi' : y ∈ B.bank i := B.closure_bank_inter_window_face i ▸ ⟨hi,hW,hFace⟩
  have hj' : y ∈ B.bank j := B.closure_bank_inter_window_face j ▸ ⟨hj,hW,hFace⟩
  exact disjoint_left.mp (B.disjoint_bank hij) hi' hj'

/-- Two windows of the same final face give exactly the same physical
overlap of the closed banks as of their open banks off the graph.
Here the two bank indices can come from different finite label types. -/
public theorem closure_banks_overlap_off_frontier {y : M} {J : Type*}
    (B' : MaterialFaceLocalBanks A y J) (i : ι) (j : J) :
    (closure (B.bank i) ∩ closure (B'.bank j)) ∩ ((B.window ∩ B'.window) ∩ A) =
      B.bank i ∩ B'.bank j := by
  have hBi : B.bank i ⊆ B.window ∩ A := B.union_bank ▸ subset_iUnion B.bank i
  have hBj : B'.bank j ⊆ B'.window ∩ A := B'.union_bank ▸ subset_iUnion B'.bank j
  exact subset_antisymm (fun _ ⟨⟨hi,hj⟩,⟨⟨hW,hW'⟩,hA⟩⟩ ↦
    ⟨B.closure_bank_inter_window_face i ▸ ⟨hi,hW,hA⟩,
     B'.closure_bank_inter_window_face j ▸ ⟨hj,hW',hA⟩⟩)
    (fun _ ⟨hi,hj⟩ ↦ ⟨⟨subset_closure hi,subset_closure hj⟩,⟨⟨(hBi hi).1,(hBj hj).1⟩,(hBi hi).2⟩⟩)

/-- A finite choice of genuine local bank windows covers a compact
physical frontier. The physical closure inside these windows is then
covered by the associated tagged closed banks. -/
public theorem exists_finite_frontier_bank_cover (hK : IsCompact (frontier A))
    {I : ↥(frontier A) → Type*} [∀ x, Finite (I x)]
    (B : ∀ x : ↥(frontier A), MaterialFaceLocalBanks A x.val (I x)) :
    ∃ s : Finset ↥(frontier A), frontier A ⊆ ⋃ x ∈ s, (B x).window ∧
      closure A ∩ (⋃ x ∈ s, (B x).window) ⊆ ⋃ x ∈ s, ⋃ i, closure ((B x).bank i) := by
  obtain ⟨s,hCover⟩ := hK.elim_nhds_subcover' (fun x hx ↦ (B ⟨x,hx⟩).window)
    (fun x hx ↦ (B ⟨x,hx⟩).isOpen_window.mem_nhds (B ⟨x,hx⟩).mem_window)
  refine ⟨s,hCover,?_⟩
  rintro y ⟨hy,hWindow⟩
  obtain ⟨z,hzs,hyz⟩ := mem_iUnion₂.mp hWindow
  have hBank : y ∈ (⋃ j, closure ((B z).bank j)) ∩ (B z).window :=
    (B z).iUnion_closure_bank_inter_window.symm ▸ ⟨hy,hyz⟩
  exact mem_iUnion₂.mpr ⟨z,hzs,hBank.1⟩

end MaterialFaceLocalBanks

end LeanGeometry.Ilmanen1995
