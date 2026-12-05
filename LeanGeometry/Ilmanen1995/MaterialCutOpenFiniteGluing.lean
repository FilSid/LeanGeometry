module

public import LeanGeometry.Ilmanen1995.MaterialCutOpenTopology
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Separation.Regular

/-! # Finite compact gluing of the cut-open material face -/

namespace LeanGeometry.Ilmanen1995.MaterialCutOpen

open Filter Function Set Topology

variable {M : Type*} [TopologicalSpace M] {A : Set M}

/-- The part of one lifted bank above a compact set in its physical window. -/
@[expose] public def bankPatch {x : ↥(closure A)} {ι : Type}
    (B : MaterialCenteredBankFamily A x.val ι) (K : Set ↥(closure A)) (i : ι) :
    Set (MaterialCutOpen A) :=
  project ⁻¹' K ∩ lift B.banks.window (B.banks.bank i)

/-- Above the indicated part of the physical window, all the other banks
are exactly the complement of the chosen lifted bank. -/
public theorem bankPatch_eq_sdiff {x : ↥(closure A)} {ι : Type}
    (B : MaterialCenteredBankFamily A x.val ι) {K : Set ↥(closure A)}
    (hK : K ⊆ Subtype.val ⁻¹' B.banks.window) (i : ι) :
    bankPatch B K i = project ⁻¹' K \
      ⋃ j : {j : ι // j ≠ i}, lift B.banks.window (B.banks.bank j.val) := by
  ext p
  constructor
  · intro hp
    refine ⟨hp.1,?_⟩
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    have hw : p.project.val ∈ B.banks.window := hK hp.1
    obtain ⟨k,_,hk⟩ := p.side.existsUnique_isOn_bank B.banks hw
    exact j.property ((hk j.val hj.2).trans (hk i hp.2.2).symm)
  · rintro ⟨hpK,hAvoid⟩
    have hw : p.project.val ∈ B.banks.window := hK hpK
    obtain ⟨j,hj,_⟩ := p.side.existsUnique_isOn_bank B.banks hw
    have hji : j = i := by
      by_contra h
      exact hAvoid (mem_iUnion_of_mem ⟨j,h⟩ ⟨hw,hj⟩)
    exact ⟨hpK,hw,hji ▸ hj⟩

/-- Each bank patch is open and closed relative to the full inverse
image of its compact physical set. -/
public theorem isClopen_bankPatch_preimage {x : ↥(closure A)} {ι : Type}
    (B : MaterialCenteredBankFamily A x.val ι) {K : Set ↥(closure A)}
    (hK : K ⊆ Subtype.val ⁻¹' B.banks.window) (i : ι) :
    IsClopen (Subtype.val ⁻¹' bankPatch B K i : Set ↥(project ⁻¹' K)) := by
  have hOther : IsOpen
      (⋃ j : {j : ι // j ≠ i}, lift (A := A) B.banks.window (B.banks.bank j.val)) :=
    isOpen_iUnion fun j ↦ isOpen_lift B.banks.isOpen_window (B.banks.open_bank j.val)
  constructor
  · rw [bankPatch_eq_sdiff B hK i]
    have h : (Subtype.val ⁻¹' (project ⁻¹' K \
        ⋃ j : {j : ι // j ≠ i}, lift B.banks.window (B.banks.bank j.val)) :
        Set ↥(project ⁻¹' K)) =
        Subtype.val ⁻¹' (⋃ j : {j : ι // j ≠ i},
          lift B.banks.window (B.banks.bank j.val))ᶜ := by
      ext p
      exact ⟨And.right,fun h ↦ ⟨p.property,h⟩⟩
    rw [h]
    exact hOther.isClosed_compl.preimage continuous_subtype_val
  · have h : (Subtype.val ⁻¹' bankPatch B K i : Set ↥(project ⁻¹' K)) =
        Subtype.val ⁻¹' lift B.banks.window (B.banks.bank i) := by
      ext p
      exact ⟨And.right,fun h ↦ ⟨p.property,h⟩⟩
    rw [h]
    exact (isOpen_lift B.banks.isOpen_window (B.banks.open_bank i)).preimage continuous_subtype_val

/-- Properness gives compactness of the entire physical inverse image.
The bank patch is a closed subset of that compact set. -/
public theorem isCompact_bankPatch [T2Space M] {x : ↥(closure A)} {ι : Type}
    (B : MaterialCenteredBankFamily A x.val ι) {K : Set ↥(closure A)}
    (hK : K ⊆ Subtype.val ⁻¹' B.banks.window) (hCompact : IsCompact K) (i : ι)
    (hProper : IsProperMap (project : MaterialCutOpen A → ↥(closure A))) :
    IsCompact (bankPatch B K i) := by
  have hOther : IsOpen
      (⋃ j : {j : ι // j ≠ i}, lift (A := A) B.banks.window (B.banks.bank j.val)) :=
    isOpen_iUnion fun j ↦ isOpen_lift B.banks.isOpen_window (B.banks.open_bank j.val)
  rw [bankPatch_eq_sdiff B hK i]
  apply (hProper.isCompact_preimage hCompact).of_isClosed_subset _ sdiff_subset
  exact (hCompact.isClosed.preimage continuous_project).sdiff hOther

/-- Finitely many actual centered families, with compact restrictions
contained in their physical windows and interior covering of the base. -/
public structure FiniteBankCover (A : Set M) where
  count : ℕ
  center : Fin count → ↥(closure A)
  labels : Fin count → Type
  finiteLabels : ∀ i, Finite (labels i)
  family : ∀ i, MaterialCenteredBankFamily A (center i).val (labels i)
  base : Fin count → Set ↥(closure A)
  compact_base : ∀ i, IsCompact (base i)
  base_in_window : ∀ i, base i ⊆ Subtype.val ⁻¹' (family i).banks.window
  interior_cover : ∀ x : ↥(closure A), ∃ i, x ∈ interior (base i)

/-- The neighborhoods are chosen in the compact Hausdorff physical
closure itself. Their interiors have a finite subcover. -/
public theorem exists_finiteBankCover [T2Space M] (hA : IsCompact (closure A))
    (hLocal : ∀ x : ↥(closure A), ∃ ι : Type, Finite ι ∧
      Nonempty (MaterialCenteredBankFamily A x.val ι)) :
    Nonempty (FiniteBankCover A) := by
  classical
  let : CompactSpace ↥(closure A) := isCompact_iff_compactSpace.mp hA
  choose J hJ hB using hLocal
  let B (x : ↥(closure A)) := (hB x).some
  have hSmall (x : ↥(closure A)) :
      ∃ K : Set ↥(closure A), IsCompact K ∧ x ∈ interior K ∧
        K ⊆ Subtype.val ⁻¹' (B x).banks.window := by
    have hW : IsOpen (Subtype.val ⁻¹' (B x).banks.window : Set ↥(closure A)) :=
      (B x).banks.isOpen_window.preimage continuous_subtype_val
    obtain ⟨K,⟨hNbh,hKC,_⟩,hKW⟩ := (isCompact_isClosed_basis_nhds x).mem_iff.mp
      (hW.mem_nhds (B x).banks.mem_window)
    exact ⟨K,hKC,mem_interior_iff_mem_nhds.mpr hNbh,hKW⟩
  choose K hKC hInt hWin using hSmall
  have hCover : (univ : Set ↥(closure A)) ⊆ ⋃ x, interior (K x) :=
    fun x _ ↦ mem_iUnion_of_mem x (hInt x)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ interior (K x))
    (fun _ ↦ isOpen_interior) hCover
  let e := (Fintype.equivFin ↥s).symm
  refine ⟨⟨Fintype.card ↥s,fun i ↦ (e i).val,fun i ↦ J (e i).val,
    fun i ↦ hJ (e i).val,fun i ↦ B (e i).val,fun i ↦ K (e i).val,
    fun i ↦ hKC (e i).val,fun i ↦ hWin (e i).val,?_⟩⟩
  intro x
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨e.symm ⟨y,hy⟩,by simpa using hxy⟩

namespace FiniteBankCover

variable (C : FiniteBankCover A)

/-- Labels preserve the distinction between the different local banks
of any one physical center. -/
public abbrev Label := Σ i, C.labels i

public theorem finite_label : Finite C.Label := by
  let (i : Fin C.count) : Finite (C.labels i) := C.finiteLabels i
  infer_instance

/-- The actual closed lifted pieces with which the gluing is performed. -/
@[expose] public def patch (l : C.Label) : Set (MaterialCutOpen A) :=
  bankPatch (C.family l.1) (C.base l.1) l.2

public theorem isCompact_patch [T2Space M]
    (hProper : IsProperMap (project : MaterialCutOpen A → ↥(closure A))) (l : C.Label) :
    IsCompact (C.patch l) :=
  isCompact_bankPatch (C.family l.1) (C.base_in_window l.1) (C.compact_base l.1) l.2 hProper

/-- Points in the disjoint sum still carry their patch label even
where two representations give the same intrinsic side. -/
public abbrev PatchPoint := Σ l : C.Label, ↥(C.patch l)

@[expose] public def includePoint (p : C.PatchPoint) : MaterialCutOpen A := p.2.val

public theorem continuous_includePoint : Continuous C.includePoint :=
  continuous_sigma fun _ ↦ continuous_subtype_val

public theorem surjective_includePoint : Surjective C.includePoint := by
  intro p
  obtain ⟨i,hi⟩ := C.interior_cover p.project
  have hpK := interior_subset hi
  have hpW : p.project.val ∈ (C.family i).banks.window := C.base_in_window i hpK
  obtain ⟨j,hj,_⟩ := p.side.existsUnique_isOn_bank (C.family i).banks hpW
  exact ⟨⟨⟨i,j⟩,⟨p,hpK,hpW,hj⟩⟩,rfl⟩

public theorem compactSpace_patchPoint [T2Space M]
    (hProper : IsProperMap (project : MaterialCutOpen A → ↥(closure A))) :
    CompactSpace C.PatchPoint := by
  let : Finite C.Label := C.finite_label
  let (l : C.Label) : CompactSpace ↥(C.patch l) :=
    isCompact_iff_compactSpace.mp (C.isCompact_patch hProper l)
  infer_instance

/-- The quotient identifies only representatives of the same actual
cut-open point. The characterization below reads this in material data. -/
@[expose] public def gluingSetoid : Setoid C.PatchPoint := Setoid.ker C.includePoint

public theorem gluing_iff_same_point_and_side (p q : C.PatchPoint) :
    C.gluingSetoid.r p q ↔
      (C.includePoint p).project = (C.includePoint q).project ∧
        HEq (C.includePoint p).side (C.includePoint q).side := by
  change C.includePoint p = C.includePoint q ↔ _
  rcases C.includePoint p with ⟨x,g⟩
  rcases C.includePoint q with ⟨y,h⟩
  rw [MaterialCutOpen.mk.injEq]

/-- The finite disjoint union of actual compact lifted patches maps by
inclusion onto the Hausdorff cut-open face. Its quotient by equality
of the projected point and the side germ is canonically homeomorphic
to the cut-open face. -/
public theorem exists_gluingHomeomorph [T2Space M]
    (hProper : IsProperMap (project : MaterialCutOpen A → ↥(closure A))) :
    ∃ e : Quotient C.gluingSetoid ≃ₜ MaterialCutOpen A,
      ∀ p : C.PatchPoint, e (Quotient.mk C.gluingSetoid p) = C.includePoint p := by
  let : T2Space (MaterialCutOpen A) := MaterialCutOpen.t2Space
  let : CompactSpace C.PatchPoint := C.compactSpace_patchPoint hProper
  let f : C(C.PatchPoint, MaterialCutOpen A) := ⟨C.includePoint,C.continuous_includePoint⟩
  have hq : IsQuotientMap f :=
    f.continuous.isClosedMap.isQuotientMap f.continuous C.surjective_includePoint
  exact ⟨hq.homeomorph,fun _ ↦ rfl⟩

end FiniteBankCover

/-- A compact material closure with locally finite actual centered banks has
a finite compact gluing presentation preserving each individual side germ. -/
public theorem exists_finite_bank_gluing [T2Space M] (hA : IsCompact (closure A))
    (hLocal : ∀ x : ↥(closure A), ∃ ι : Type, Finite ι ∧
      Nonempty (MaterialCenteredBankFamily A x.val ι)) :
    ∃ C : FiniteBankCover A, Finite C.Label ∧
      (∀ l : C.Label, IsCompact (C.patch l)) ∧ CompactSpace C.PatchPoint ∧
      ∃ e : Quotient C.gluingSetoid ≃ₜ MaterialCutOpen A,
        ∀ p : C.PatchPoint, e (Quotient.mk C.gluingSetoid p) = C.includePoint p := by
  obtain ⟨C⟩ := exists_finiteBankCover hA hLocal
  have hProper := isProperMap_project hLocal
  exact ⟨C,C.finite_label,C.isCompact_patch hProper,C.compactSpace_patchPoint hProper,
    C.exists_gluingHomeomorph hProper⟩

end LeanGeometry.Ilmanen1995.MaterialCutOpen
