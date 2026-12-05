module

public import LeanGeometry.Ilmanen1995.RegularBallCommonChordNodes

/-! # The material projection of the selected marked polygon core -/

namespace LeanGeometry.Ilmanen1995.MarkedNativeChordCore

open Function Set Topology
open scoped unitInterval

local notation "S¹" => AddCircle (1 : ℝ)

variable {M : Type*} [TopologicalSpace M] {U : Set M}
  {F : MaterialFaceSlitFamily U} {f : ConnectedComponents ↥U}
  {phase : S¹ ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f))}
  {n k m : ℕ} {γ : Fin n → ℝ → ℂ}

/-- The selected core lies on the genuine material interior, since the
outer shore is the entire boundary and the core meets only the inner ring. -/
public theorem core_subset_projectedInterior
    (C : MarkedNativeChordCore phase γ k m) (hA : IsOpen (F.finalFace f))
    {x : MaterialCutOpen (F.finalFace f)} (hx : x ∈ C.track.core) :
    x.project.val ∈ F.finalFace f := by
  by_contra h
  have hxB : x ∈ MaterialCutOpen.boundary (F.finalFace f) := by
    change x.project.val ∈ _root_.frontier (F.finalFace f)
    rw [hA.frontier_eq]
    exact ⟨x.project.property,h⟩
  obtain ⟨t,ht⟩ := phase.surjective ⟨x,hxB⟩
  have hOuter : C.track.annulus (t,0) = x := by
    rw [C.track.outer t,ht]
  obtain ⟨s,hs⟩ : x ∈ range (fun t : S¹ ↦ C.track.annulus (t,1)) :=
    C.track.meet ▸ ⟨hx,⟨(t,0),hOuter⟩⟩
  have he := congrArg Prod.snd (C.track.embedded.injective (hOuter.trans hs.symm))
  exact zero_ne_one he

/-- The coordinate chart of the actual face identifies the same chosen
material core with its marked simplicial carrier. Its inverse is the
planar coordinate inverse followed by the unique interior lift. -/
@[expose] public noncomputable def coreHomeomorph [LocallyConnectedSpace M]
    (C : MarkedNativeChordCore phase γ k m) (hA : IsOpen (F.finalFace f)) :
    ↥C.track.core ≃ₜ ↥C.K.space := by
  have closure_finalFace_subset_chart :
      closure (F.finalFace f) ⊆ (F.chart f).source :=
    (closure_mono sdiff_subset).trans (F.closure_source f)

  have ofInterior_project_eq (x : MaterialCutOpen (F.finalFace f))
      (hx : x.project.val ∈ F.finalFace f) :
      MaterialCutOpen.ofInterior hA ⟨x.project.val,hx⟩ = x := by
    have hr : x ∈ range (MaterialCutOpen.ofInterior hA) :=
      (MaterialCutOpen.range_ofInterior hA).symm ▸ hx
    obtain ⟨y,hy⟩ := hr
    have he : y = ⟨x.project.val,hx⟩ := Subtype.ext
      (congrArg (fun z : MaterialCutOpen (F.finalFace f) ↦ z.project.val) hy)
    rw [← he]
    exact hy

  let p (x : MaterialCutOpen (F.finalFace f)) :=
    complexToSchoenfliesPlane (F.chart f x.project.val)
  let q₀ (z : ↥C.K.space) := (F.chart f).symm (complexToSchoenfliesPlane.symm z.val)
  have hImage : p '' C.track.core = C.K.space := C.track.core_image.trans C.space.symm
  have hCoord (z : ↥C.K.space) : ∃ x ∈ C.track.core, p x = z.val := by
    have hz : z.val ∈ p '' C.track.core := hImage.symm ▸ z.property
    exact hz
  have hInverse (z : ↥C.K.space) {x : MaterialCutOpen (F.finalFace f)}
      (hx : p x = z.val) : q₀ z = x.project.val := by
    have hp : complexToSchoenfliesPlane.symm z.val = F.chart f x.project.val := by
      rw [← hx]
      exact complexToSchoenfliesPlane.symm_apply_apply _
    rw [show q₀ z = (F.chart f).symm (complexToSchoenfliesPlane.symm z.val) from rfl,hp]
    exact (F.chart f).left_inv (closure_finalFace_subset_chart x.project.property)
  have hInterior (z : ↥C.K.space) : q₀ z ∈ F.finalFace f := by
    obtain ⟨x,hx,hxz⟩ := hCoord z
    rw [hInverse z hxz]
    exact C.core_subset_projectedInterior hA hx
  let q (z : ↥C.K.space) := MaterialCutOpen.ofInterior hA ⟨q₀ z,hInterior z⟩
  have hRead (z : ↥C.K.space) {x : MaterialCutOpen (F.finalFace f)} (hx : p x = z.val)
      (hi : x.project.val ∈ F.finalFace f) : q z = x := by
    change MaterialCutOpen.ofInterior hA ⟨q₀ z,hInterior z⟩ = x
    have he : (⟨q₀ z,hInterior z⟩ : F.finalFace f) = ⟨x.project.val,hi⟩ :=
      Subtype.ext (hInverse z hx)
    rw [he]
    exact ofInterior_project_eq x hi
  have hQ (z : ↥C.K.space) : q z ∈ C.track.core := by
    obtain ⟨x,hx,hxz⟩ := hCoord z
    rw [hRead z hxz (C.core_subset_projectedInterior hA hx)]
    exact hx
  let forward (x : ↥C.track.core) : ↥C.K.space :=
    ⟨p x.val,hImage ▸ mem_image_of_mem p x.property⟩
  refine
    { toFun := forward
      invFun := fun z ↦ ⟨q z,hQ z⟩
      left_inv := fun x ↦ Subtype.ext (hRead (forward x) rfl (C.core_subset_projectedInterior hA x.property))
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro z
    obtain ⟨x,hx,hxz⟩ := hCoord z
    apply Subtype.ext
    change p (q z) = z.val
    rwa [hRead z hxz (C.core_subset_projectedInterior hA hx)]
  · have hChart : Continuous (fun x : ↥C.track.core ↦ F.chart f x.val.project.val) :=
      (F.chart f).continuousOn.comp_continuous
        (continuous_subtype_val.comp (MaterialCutOpen.continuous_project.comp continuous_subtype_val))
        (fun x ↦ closure_finalFace_subset_chart x.val.project.property)
    exact (complexToSchoenfliesPlane.continuous.comp hChart).subtype_mk _
  · have hTarget (z : ↥C.K.space) : complexToSchoenfliesPlane.symm z.val ∈ (F.chart f).target := by
      obtain ⟨x,_,hxz⟩ := hCoord z
      rw [← hxz]
      change complexToSchoenfliesPlane.symm (complexToSchoenfliesPlane (F.chart f x.project.val)) ∈
        (F.chart f).target
      rw [complexToSchoenfliesPlane.symm_apply_apply]
      exact (F.chart f).map_source (closure_finalFace_subset_chart x.project.property)
    have hQ₀ : Continuous q₀ := (F.chart f).continuousOn_symm.comp_continuous
      (complexToSchoenfliesPlane.symm.continuous.comp continuous_subtype_val) hTarget
    exact ((MaterialCutOpen.isOpenEmbedding_ofInterior hA).continuous.comp
      (hQ₀.subtype_mk hInterior)).subtype_mk hQ

/-- The forward map is the original coordinate projection. -/
public theorem coreHomeomorph_apply [LocallyConnectedSpace M]
    (C : MarkedNativeChordCore phase γ k m) (hA : IsOpen (F.finalFace f)) (x : ↥C.track.core) :
    (C.coreHomeomorph hA x).val = complexToSchoenfliesPlane (F.chart f x.val.project.val) := rfl

/-- The inverse reads as the original inverse chart on each selected
physical mesh coordinate. -/
public theorem coreHomeomorph_symm_project [LocallyConnectedSpace M]
    (C : MarkedNativeChordCore phase γ k m) (hA : IsOpen (F.finalFace f)) (z : ↥C.K.space) :
    ((C.coreHomeomorph hA).symm z).val.project.val =
      (F.chart f).symm (complexToSchoenfliesPlane.symm z.val) := rfl

end LeanGeometry.Ilmanen1995.MarkedNativeChordCore
