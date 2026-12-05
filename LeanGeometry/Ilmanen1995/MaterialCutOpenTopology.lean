module

public import LeanGeometry.Ilmanen1995.MaterialBankGerms
public import LeanGeometry.Ilmanen1995.MaterialSideGermCompactness

/-! # The topology of the cut-open material face -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped Topology

/-- Above each point of the actual material closure, retain its separate
side germs. The material projection forgets the side. -/
public structure MaterialCutOpen {M : Type*} [TopologicalSpace M] (A : Set M) where
  project : ↥(closure A)
  side : MaterialBankGerm A project.val

namespace MaterialCutOpen

variable {M : Type*} [TopologicalSpace M] {A : Set M}

/-- Lift a physical window and a set of open face points to the sides
eventually occupying that set in the window. -/
@[expose] public def lift (W S : Set M) : Set (MaterialCutOpen A) :=
  {p | p.project.val ∈ W ∧ p.side.IsOn S}

private theorem lift_inter {W S V T : Set M} :
    (lift (A := A) W S) ∩ lift V T = lift (W ∩ V) (S ∩ T) := by
  ext p
  exact ⟨fun h ↦ ⟨⟨h.1.1,h.2.1⟩,MaterialBankGerm.isOn_inter_iff.mpr ⟨h.1.2,h.2.2⟩⟩,
    fun h ↦ ⟨⟨h.1.1,(MaterialBankGerm.isOn_inter_iff.mp h.2).1⟩,
      ⟨h.1.2,(MaterialBankGerm.isOn_inter_iff.mp h.2).2⟩⟩⟩

/-- The lifted open windows and open material subsets form a basis;
their pairwise intersections are given by the two actual intersections. -/
public instance instTopologicalSpace : TopologicalSpace (MaterialCutOpen A) where
  IsOpen U := ∀ p ∈ U, ∃ W S, IsOpen W ∧ IsOpen S ∧ p ∈ lift W S ∧ lift W S ⊆ U
  isOpen_univ := by
    intro p _
    refine ⟨univ,univ,isOpen_univ,isOpen_univ,⟨mem_univ _,?_⟩,subset_univ _⟩
    exact MaterialBankGerm.isOn_mono p.side.isOn_face (subset_univ _)
  isOpen_inter U V hU hV := by
    rintro p ⟨hpU,hpV⟩
    obtain ⟨W,S,hW,hS,hp,hWU⟩ := hU p hpU
    obtain ⟨W',S',hW',hS',hp',hWV⟩ := hV p hpV
    refine ⟨W ∩ W',S ∩ S',hW.inter hW',hS.inter hS',?_,?_⟩
    · rw [← lift_inter]
      exact ⟨hp,hp'⟩
    · rw [← lift_inter]
      exact inter_subset_inter hWU hWV
  isOpen_sUnion U hU := by
    intro p hp
    obtain ⟨V,hV,hpV⟩ := mem_sUnion.mp hp
    obtain ⟨W,S,hW,hS,hp,hSub⟩ := hU V hV p hpV
    exact ⟨W,S,hW,hS,hp,hSub.trans (subset_sUnion_of_mem hV)⟩

public theorem isOpen_iff_lifts {U : Set (MaterialCutOpen A)} :
    IsOpen U ↔ ∀ p ∈ U, ∃ W S, IsOpen W ∧ IsOpen S ∧ p ∈ lift W S ∧ lift W S ⊆ U := Iff.rfl

public theorem isOpen_lift {W S : Set M} (hW : IsOpen W) (hS : IsOpen S) :
    IsOpen (lift (A := A) W S) :=
  isOpen_iff_lifts.mpr fun _ hp ↦ ⟨W,S,hW,hS,hp,Subset.rfl⟩

/-- The projection to the actual material closure is continuous. -/
public theorem continuous_project : Continuous (project : MaterialCutOpen A → ↥(closure A)) := by
  rw [continuous_def]
  intro W hW
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hW
  have h : project ⁻¹' (Subtype.val ⁻¹' V) = lift (A := A) V univ :=
    Subset.antisymm (fun p hp ↦ ⟨hp,MaterialBankGerm.isOn_mono p.side.isOn_face (subset_univ _)⟩)
      (fun _ hp ↦ hp.1)
  rw [h]
  exact isOpen_lift hV isOpen_univ

/-- The physical fiber is the germ space at that point. -/
public def projectFiberEquiv (x : ↥(closure A)) :
    {p : MaterialCutOpen A // p.project = x} ≃ MaterialBankGerm A x.val where
  toFun p := p.property ▸ p.val.side
  invFun g := ⟨⟨x,g⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨y,g⟩,h⟩
    change y = x at h
    subst y
    rfl
  right_inv _ := rfl

/-- The physical fiber is exactly the distinct labels of any centered
family at the physical point, with no collapse of two opposite banks. -/
public noncomputable def projectFiberEquivBank (x : ↥(closure A)) {ι : Type}
    (B : MaterialCenteredBankFamily A x.val ι) :
    {p : MaterialCutOpen A // p.project = x} ≃ ι :=
  (projectFiberEquiv x).trans (MaterialBankGerm.equivBank B).symm

@[simp] public theorem projectFiberEquivBank_symm_apply (x : ↥(closure A)) {ι : Type}
    (B : MaterialCenteredBankFamily A x.val ι) (i : ι) :
    ((projectFiberEquivBank x B).symm i).val = ⟨x,MaterialBankGerm.ofBank B i⟩ := by
  change ((projectFiberEquiv x).symm (MaterialBankGerm.equivBank B i)).val = _
  rw [MaterialBankGerm.equivBank_apply]
  rfl

/-- Every physical point of the closure which has a centered family has a
point above it in the cut-open face. -/
public theorem surjective_project
    (hLocal : ∀ x : ↥(closure A), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily A x.val ι)) :
    Surjective (project : MaterialCutOpen A → ↥(closure A)) := by
  intro x
  obtain ⟨ι,⟨B⟩⟩ := hLocal x
  obtain ⟨z,hzW,hzA⟩ := mem_closure_iff.mp x.property _ B.banks.isOpen_window B.banks.mem_window
  obtain ⟨i,_⟩ := mem_iUnion.mp (B.banks.union_bank.symm ▸
    (show z ∈ B.banks.window ∩ A from ⟨hzW,hzA⟩))
  exact ⟨⟨x,MaterialBankGerm.ofBank B i⟩,rfl⟩

/-- Two different points over the same physical point are separated by
open lifted banks. Points with different projections are already
separated in the material surface. -/
public theorem t2Space [T2Space M] : T2Space (MaterialCutOpen A) := by
  constructor
  rintro ⟨x,g⟩ ⟨y,k⟩ hne
  by_cases hxy : x = y
  · subst y
    have hgk : g ≠ k := fun h ↦ hne (h ▸ rfl)
    induction g using Quotient.inductionOn with
    | _ r =>
      rcases r with ⟨s,⟨ι,B,i,rfl⟩⟩
      obtain ⟨j,hj,_⟩ := k.existsUnique_isOn_bank B.banks B.banks.mem_window
      have hji : i ≠ j := fun h ↦ hgk (h.symm ▸ (k.eq_of_isOn_centered_bank B j hj).symm)
      have hi : (MaterialBankGerm.ofBank B i).IsOn (B.banks.bank i) :=
        (MaterialBankGerm.isOn_ofBank_iff B i).mpr (Filter.Eventually.of_forall fun _ h ↦ h)
      refine ⟨lift B.banks.window (B.banks.bank i),lift B.banks.window (B.banks.bank j),
        isOpen_lift B.banks.isOpen_window (B.banks.open_bank i),
        isOpen_lift B.banks.isOpen_window (B.banks.open_bank j),
        ⟨B.banks.mem_window,hi⟩,⟨B.banks.mem_window,hj⟩,?_⟩
      refine disjoint_left.mpr fun p hpi hpj ↦ p.side.not_isOn_empty ?_
      exact MaterialBankGerm.isOn_mono (MaterialBankGerm.isOn_inter_iff.mpr ⟨hpi.2,hpj.2⟩)
        (disjoint_iff_inter_eq_empty.mp (B.banks.disjoint_bank hji)).subset
  · obtain ⟨W,V,hW,hV,hx,hy,hD⟩ := t2_separation hxy
    exact ⟨project ⁻¹' W,project ⁻¹' V,hW.preimage continuous_project,hV.preimage continuous_project,
      hx,hy,hD.preimage _⟩

/-- A centered material family supplies all lifts over its window. Each
lift can be shrunk into every open neighborhood of its central germ. -/
public def sideGermNeighborhood (x : ↥(closure A)) {ι : Type}
    (B : MaterialCenteredBankFamily A x.val ι) :
    MaterialSideGermNeighborhood (project : MaterialCutOpen A → ↥(closure A)) x ι where
  window := Subtype.val ⁻¹' B.banks.window
  isOpen_window := B.banks.isOpen_window.preimage continuous_subtype_val
  mem_window := B.banks.mem_window
  lift i := lift B.banks.window (B.banks.bank i)
  center i := ⟨x,MaterialBankGerm.ofBank B i⟩
  project_center _ := rfl
  cover := by
    intro p hp
    obtain ⟨i,hi,_⟩ := p.side.existsUnique_isOn_bank B.banks hp
    exact mem_iUnion.mpr ⟨i,hp,hi⟩
  shrink := by
    intro i U hU hCenter
    obtain ⟨W,S,hW,hS,⟨hxW,hOn⟩,hSub⟩ := isOpen_iff_lifts.mp hU _ hCenter
    have hE := (MaterialBankGerm.isOn_ofBank_iff B i).mp hOn
    obtain ⟨V,hVle,hV,hxV⟩ := eventually_nhds_iff.mp hE
    refine ⟨Subtype.val ⁻¹' (V ∩ W),(hV.inter hW).preimage continuous_subtype_val,
      ⟨hxV,hxW⟩,?_⟩
    intro p hp
    have hpV : p.project.val ∈ V ∩ W := hp.2
    have hInt := (MaterialBankGerm.isOn_inter_nhds_iff (hV.mem_nhds hpV.1)).mpr hp.1.2
    exact hSub ⟨hpV.2,MaterialBankGerm.isOn_mono hInt (fun z hz ↦ hVle z hz.2 hz.1)⟩

/-- From actual finite centered material families the projection of the
cut-open face is proper. All the required local lift data are constructed
by the side-germ topology. -/
public theorem isProperMap_project [T2Space M]
    (hLocal : ∀ x : ↥(closure A), ∃ ι : Type, Finite ι ∧ Nonempty (MaterialCenteredBankFamily A x.val ι)) :
    IsProperMap (project : MaterialCutOpen A → ↥(closure A)) := by
  let : T2Space (MaterialCutOpen A) := t2Space
  apply isProperMap_of_finite_sideGermNeighborhoods project continuous_project
  · intro x
    obtain ⟨ι,hFin,⟨B⟩⟩ := hLocal x
    let := hFin
    exact (sideGermNeighborhood x B).finite_fiber
  · intro x
    obtain ⟨ι,hFin,⟨B⟩⟩ := hLocal x
    exact ⟨ι,hFin,⟨sideGermNeighborhood x B⟩⟩

/-- Taking a compact physical closure gives a compact Hausdorff cut-open
space, even though the projection can have more than one side above a
physical boundary point. -/
public theorem compactSpace [T2Space M] (hA : IsCompact (closure A))
    (hLocal : ∀ x : ↥(closure A), ∃ ι : Type, Finite ι ∧ Nonempty (MaterialCenteredBankFamily A x.val ι)) :
    CompactSpace (MaterialCutOpen A) := by
  let : CompactSpace ↥(closure A) := isCompact_iff_compactSpace.mp hA
  exact ⟨by simpa only [preimage_univ] using (isProperMap_project hLocal).isCompact_preimage isCompact_univ⟩

end MaterialCutOpen

end LeanGeometry.Ilmanen1995
