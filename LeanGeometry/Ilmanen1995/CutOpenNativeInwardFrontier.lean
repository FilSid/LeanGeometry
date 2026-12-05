module

public import LeanGeometry.Ilmanen1995.InwardPushExterior

/-! # Literal frontier and exterior of the pushed material face -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open Set Function Topology

variable {M : Type*} [TopologicalSpace M] [LocallyConnectedSpace M] {U : Set M}
  (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U)

local notation "A" => MaterialFaceSlitFamily.finalFace F f
set_option quotPrecheck false in
local notation "V" => {x : MaterialCutOpen A | x.project.val ∈ A}

/-- The original planar chart composed with projection is open and
one-to-one on the true material interior of the cut-open face. -/
public theorem isOpenEmbedding_planarProject_interior (hA : IsOpen A) :
    IsOpenEmbedding (fun x : ↥V ↦ (F.chart f) x.val.project.val) := by
  let E := F.chart f
  have hSource : closure A ⊆ E.source :=
    (closure_mono (sdiff_subset : A ⊆ connectedComponentIn U (F.representative f).val)).trans
      (F.closure_source f)
  have hEA : IsOpenEmbedding (fun x : A ↦ E x.val) :=
    E.isOpenEmbedding_restrict.comp
      (Topology.IsOpenEmbedding.inclusion (subset_closure.trans hSource)
        (hA.preimage continuous_subtype_val))
  let h : A ≃ₜ ↥V := (MaterialCutOpen.isOpenEmbedding_ofInterior hA).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (MaterialCutOpen.range_ofInterior hA))
  have he (x : ↥V) : E x.val.project.val = E (h.symm x).val := by
    have hLift := congrArg (fun y : ↥V ↦ y.val) (h.apply_symm_apply x)
    change MaterialCutOpen.ofInterior hA (h.symm x) = x.val at hLift
    exact (congrArg (fun z : MaterialCutOpen A ↦ E z.project.val) hLift).symm
  change IsOpenEmbedding (fun x : ↥V ↦ E x.val.project.val)
  rw [show (fun x : ↥V ↦ E x.val.project.val) = (fun x : A ↦ E x.val) ∘ h.symm
    from funext he]
  exact hEA.comp h.symm.isOpenEmbedding

/-- The compact image of the actual cut-open space has as its literal
planar frontier the inward image of the genuine boundary visits. Its
true interior projects to the entire planar interior. -/
public theorem native_inward_projected_frontier (hA : IsOpen A)
    [CompactSpace (MaterialCutOpen A)] (s : InwardPushStep V)
    (hInto : ∀ x, (s.push x).project.val ∈ A) :
    let q (x : MaterialCutOpen A) := (F.chart f) (s.push x).project.val
    let K := range q
    IsCompact K ∧ K ⊆ (F.chart f) '' A ∧ K = closure (interior K) ∧
      IsConnected (interior K) ∧ q '' V = interior K ∧ frontier K = q '' MaterialCutOpen.boundary A := by
  intro q K
  let E := F.chart f
  let p (x : MaterialCutOpen A) := E x.project.val
  have hSource : closure A ⊆ E.source :=
    (closure_mono (sdiff_subset : A ⊆ connectedComponentIn U (F.representative f).val)).trans
      (F.closure_source f)
  have hp : Continuous p := E.continuousOn.comp_continuous
    (continuous_subtype_val.comp MaterialCutOpen.continuous_project)
    (fun x ↦ hSource x.project.property)
  have hV : IsOpen V := hA.preimage (continuous_subtype_val.comp MaterialCutOpen.continuous_project)
  have hDense : Dense V := MaterialCutOpen.range_ofInterior hA ▸ MaterialCutOpen.denseRange_ofInterior hA
  have hB : MaterialCutOpen.boundary A = Vᶜ := by
    rw [MaterialCutOpen.boundary_eq_compl_range_ofInterior hA,MaterialCutOpen.range_ofInterior hA]
  have hOpen := F.isOpenEmbedding_planarProject_interior f hA
  have hpI : InjOn p V := fun x hx y hy he ↦
    congrArg Subtype.val (hOpen.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) he)
  have hpOpen (W : Set (MaterialCutOpen A)) (hW : IsOpen W) (hWV : W ⊆ V) :
      IsOpen (p '' W) := InwardPushStep.isOpen_image_of_isOpenMap_domRestrict hOpen.isOpenMap hW hWV
  have hsV : range s.push ⊆ V := by rintro x ⟨y,rfl⟩; exact hInto y
  obtain ⟨hK,hRegular,hInt,hFront⟩ := s.projected_frontier hV hDense hp hpI hpOpen hsV
  let : ConnectedSpace A := isConnected_iff_connectedSpace.mp (F.isConnected_finalFace f)
  have hConnectedV : IsConnected V := MaterialCutOpen.range_ofInterior hA ▸
    isConnected_range (MaterialCutOpen.isOpenEmbedding_ofInterior hA).continuous
  have hConnected : IsConnected (interior K) :=
    hInt ▸ hConnectedV.image _ (hp.comp s.continuous_push).continuousOn
  refine ⟨hK,?_,hRegular,hConnected,hInt,hB.symm ▸ hFront⟩
  rintro y ⟨x,rfl⟩
  exact ⟨(s.push x).project.val,hInto x,rfl⟩

/-- The complement of the pushed planar realization is connected when
the finite push tracks are attached to the true boundary. The original
connected-complement input is supplied by the actual slit chain. -/
public theorem native_inward_projected_exterior_connected (hA : IsOpen A)
    (s : InwardExteriorStep V) (hInto : ∀ x, (s.push x).project.val ∈ A) :
    IsConnected (range (fun x : MaterialCutOpen A ↦ (F.chart f) (s.push x).project.val))ᶜ := by
  let E := F.chart f
  let p (x : MaterialCutOpen A) := E x.project.val
  have hSource : closure A ⊆ E.source :=
    (closure_mono (sdiff_subset : A ⊆ connectedComponentIn U (F.representative f).val)).trans
      (F.closure_source f)
  have hp : Continuous p := E.continuousOn.comp_continuous
    (continuous_subtype_val.comp MaterialCutOpen.continuous_project)
    (fun x ↦ hSource x.project.property)
  have hOpen := F.isOpenEmbedding_planarProject_interior f hA
  have hpI : InjOn p V := fun x hx y hy he ↦
    congrArg Subtype.val (hOpen.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) he)
  have hImage : p '' V = E '' A := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.project.val,hx,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨MaterialCutOpen.ofInterior hA ⟨z,hz⟩,hz,rfl⟩
  have hBoundary : MapsTo p Vᶜ (E '' A)ᶜ := by
    rintro z hz ⟨x,hx,he⟩
    have hX : x = z.project.val := E.injOn (hSource (subset_closure hx))
      (hSource z.project.property) he
    apply hz
    change z.project.val ∈ A
    rwa [← hX]
  have hEx : IsConnected (E '' A)ᶜ := F.chart_image_finalFace f ▸ F.final_complement f
  have hsV : range s.push ⊆ V := by rintro x ⟨y,rfl⟩; exact hInto y
  exact s.isConnected_compl_projected_range hp hpI hImage hBoundary hEx hsV

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily
