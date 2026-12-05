module

public import LeanGeometry.Ilmanen1995.CutOpenCollarPlanarRealization
public import LeanGeometry.Ilmanen1995.MaterialCutOpenBoundary
public import LeanGeometry.Ilmanen1995.CutOpenBoundaryComplement

/-! # Applying the inward planar realization to an actual slit face -/

@[expose] public section

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open Set Function Topology
open scoped unitInterval

variable {M : Type*} [TopologicalSpace M] {U : Set M}
  (F : MaterialFaceSlitFamily U)

/-- The actual compact cut-open face embeds in its own final planar domain
as soon as an inward collar of its genuine boundary has been constructed.
The original connected-complement input is supplied by the slit chain. -/
theorem exists_planarRealization_of_inward_collar [T2Space M] [LocallyConnectedSpace M]
    (f : ConnectedComponents ↥U) (hA : IsOpen (F.finalFace f))
    [CompactSpace (MaterialCutOpen (F.finalFace f))]
    (c : ↥(MaterialCutOpen.boundary (F.finalFace f)) × I → MaterialCutOpen (F.finalFace f))
    (hc : Continuous c) (hInj : Injective c) (hZero : ∀ b, c (b,0) = b.val)
    (hCollarOpen : IsOpen (c '' ((univ : Set ↥(MaterialCutOpen.boundary (F.finalFace f))) ×ˢ Iio (1 : I))))
    {a : I} (ha : 0 < a) (ha₁ : a < 1) :
    let A := F.finalFace f
    let p (x : MaterialCutOpen A) := F.chart f x.project.val
    let V : Set (MaterialCutOpen A) := {x | x.project.val ∈ A}
    let K := p '' (V \ c '' ((univ : Set ↥(MaterialCutOpen.boundary A)) ×ˢ Iio a))
    IsCompact K ∧ K ⊆ F.chart f '' A ∧ K = closure (interior K) ∧
    IsConnected (interior K) ∧ IsConnected Kᶜ ∧
    ∃ e : MaterialCutOpen A ≃ₜ K,
      (∀ b, (e b.val).val = p (c (b,a))) ∧
      (fun x ↦ (e x).val) '' V = interior K ∧
      (fun x ↦ (e x).val) '' MaterialCutOpen.boundary A = frontier K := by
  intro A p V K
  let E := F.chart f
  have hSource : closure A ⊆ E.source :=
    (closure_mono (sdiff_subset : A ⊆ connectedComponentIn U (F.representative f).val)).trans
      (F.closure_source f)
  let _ : T2Space (MaterialCutOpen A) := MaterialCutOpen.t2Space
  let _ : CompactSpace ↥(MaterialCutOpen.boundary A) :=
    isCompact_iff_compactSpace.mp MaterialCutOpen.isClosed_boundary.isCompact
  have hp : Continuous p :=
    E.continuousOn.comp_continuous
      (continuous_subtype_val.comp MaterialCutOpen.continuous_project)
      (fun x ↦ hSource x.project.property)
  have hEA : IsOpenEmbedding (fun x : A ↦ E x.val) :=
    E.isOpenEmbedding_restrict.comp
      (Topology.IsOpenEmbedding.inclusion (subset_closure.trans hSource)
        (hA.preimage continuous_subtype_val))
  let Vhome : A ≃ₜ V := (MaterialCutOpen.isOpenEmbedding_ofInterior hA).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (MaterialCutOpen.range_ofInterior hA))
  have heq (x : V) : p x.val = E (Vhome.symm x).val := by
    have hLift := congrArg (fun x : V ↦ x.val) (Vhome.apply_symm_apply x)
    change MaterialCutOpen.ofInterior hA (Vhome.symm x) = x.val at hLift
    exact (congrArg p hLift).symm
  have hOpen : IsOpenEmbedding (fun x : V ↦ p x.val) := by
    simpa only [show (fun x : V ↦ p x.val) = (fun x : A ↦ E x.val) ∘ Vhome.symm from
      funext heq] using hEA.comp Vhome.symm.isOpenEmbedding
  have hpA : p '' V = E '' A := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x.project.val,hx,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨MaterialCutOpen.ofInterior hA ⟨x,hx⟩,hx,rfl⟩
  have hBoundary : MapsTo p Vᶜ (E '' A)ᶜ := by
    rintro x hx ⟨y,hy,he⟩
    have hey : y = x.project.val :=
      E.injOn (hSource (subset_closure hy)) (hSource x.project.property) he
    apply hx
    change x.project.val ∈ A
    rwa [← hey]
  have hVB : MaterialCutOpen.boundary A = Vᶜ := by
    rw [MaterialCutOpen.boundary_eq_compl_range_ofInterior hA,MaterialCutOpen.range_ofInterior hA]
  have hRange : range (fun b ↦ c (b,0)) = Vᶜ := by
    simpa only [hZero,Subtype.range_coe] using hVB
  have hEx : IsConnected (E '' A)ᶜ := F.chart_image_finalFace f ▸ F.final_complement f
  let _ : ConnectedSpace A := isConnected_iff_connectedSpace.mp (F.isConnected_finalFace f)
  have hIn : IsConnected V := isConnected_iff_connectedSpace.mpr
    (Vhome.connectedSpace_iff.mp (inferInstance : ConnectedSpace A))
  obtain ⟨hK,hSub,hClosure,hInt,hExt,e,he,hI,hB⟩ :=
    exists_compact_realization_of_inward_collar p hp hOpen hpA hBoundary hIn hEx
      c hc hInj hRange hCollarOpen ha ha₁
  exact ⟨hK,hSub,hClosure,hInt,hExt,e,fun b ↦ hZero b ▸ he b,hI,hVB.symm ▸ hB⟩

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily
