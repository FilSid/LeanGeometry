module

public import LeanGeometry.Ilmanen1995.NativeMarkedCoreProjection
public import LeanGeometry.Ilmanen1995.TriangleStokes

/-! # Lifting the selected affine center fans to the same material core -/

namespace LeanGeometry.Ilmanen1995.MarkedNativeChordCore

open Function Set Topology
open scoped unitInterval

local notation "S¹" => AddCircle (1 : ℝ)
local notation "Q" => Schoenflies.Plane
local notation "Δ" => standardCoordinateTriangle

variable {M : Type*} [TopologicalSpace M] [LocallyConnectedSpace M] {U : Set M}
  {F : MaterialFaceSlitFamily U} {f : ConnectedComponents ↥U}
  {phase : S¹ ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f))}
  {n k m : ℕ} {γ : Fin n → ℝ → ℂ}

/-- At the exact inner polygon ring, the inverse of the chosen core
chart is the end of the same material annulus. -/
public theorem coreHomeomorph_symm_eq_innerRing
    (C : MarkedNativeChordCore phase γ k m) (hA : IsOpen (F.finalFace f))
    (z : ↥C.K.space) (t : S¹) :
    ((C.coreHomeomorph hA).symm z).val = C.track.annulus (t,1) ↔
      z.val = C.track.e.symm (t,C.track.mesh.height t) := by
  let a := C.track.annulus (t,1)
  have ha : a ∈ C.track.core := by
    have h : a ∈ C.track.core ∩ range C.track.annulus :=
      C.track.meet.symm ▸ (mem_range_self t)
    exact h.1
  have hp := C.coreHomeomorph_apply hA ⟨a,ha⟩
  rw [show complexToSchoenfliesPlane (F.chart f a.project.val) =
      C.track.e.symm (t,C.track.mesh.height t) from by
    have h := C.track.positive t 1 (show (0 : ℝ) < 1 from zero_lt_one)
    change complexToSchoenfliesPlane (F.chart f a.project.val) =
      C.track.e.symm (t,C.track.a - (1 : ℝ)*(C.track.a-C.track.mesh.height t)) at h
    simpa only [one_mul,sub_sub_cancel] using h] at hp
  rw [← hp]
  constructor
  · intro h
    have he : (C.coreHomeomorph hA).symm z = ⟨a,ha⟩ := Subtype.ext h
    exact congrArg Subtype.val ((C.coreHomeomorph hA).symm_apply_eq.mp he)
  · intro h
    have he : z = C.coreHomeomorph hA ⟨a,ha⟩ := Subtype.ext h
    exact congrArg Subtype.val ((C.coreHomeomorph hA).symm_apply_eq.mpr he)

/-- Any geometric triangular subdivision of the same finite core lifts
to closed embeddings, covers precisely the material core and preserves
and reflects equalities between all of its closed parameter points. -/
public theorem exists_coreTriangleLifts
    [T2Space M] {ι : Type*}
    (C : MarkedNativeChordCore phase γ k m) (hA : IsOpen (F.finalFace f))
    (d : ι → (ℝ × ℝ) → Q)
    (hD : ∀ i, IsClosedEmbedding (fun z : Δ ↦ d i z.val))
    (hCover : (⋃ i, d i '' Δ) = C.K.space) :
    ∃ L : ι → Δ → MaterialCutOpen (F.finalFace f),
      (∀ i, IsClosedEmbedding (L i)) ∧ (⋃ i, range (L i)) = C.track.core ∧
      (∀ i z, complexToSchoenfliesPlane (F.chart f (L i z).project.val) = d i z.val) ∧
      (∀ i j z w, L i z = L j w ↔ d i z.val = d j w.val) ∧
      ∀ i z t, L i z = C.track.annulus (t,1) ↔ d i z.val = C.track.e.symm (t,C.track.mesh.height t) := by
  let : T2Space (MaterialCutOpen (F.finalFace f)) := MaterialCutOpen.t2Space
  let : CompactSpace Δ := isCompact_iff_compactSpace.mp isCompact_standardCoordinateTriangle
  let H := (C.coreHomeomorph hA).symm
  let D (i : ι) (z : Δ) : ↥C.K.space :=
    ⟨d i z.val,hCover ▸ mem_iUnion.mpr ⟨i,mem_image_of_mem _ z.property⟩⟩
  let L (i : ι) (z : Δ) := (H (D i z)).val
  have hCont (i : ι) : Continuous (L i) :=
    continuous_subtype_val.comp (H.continuous.comp ((hD i).continuous.subtype_mk _))
  have hProj (i : ι) (z : Δ) :
      complexToSchoenfliesPlane (F.chart f (L i z).project.val) = d i z.val := by
    rw [← C.coreHomeomorph_apply hA (H (D i z))]
    exact congrArg Subtype.val ((C.coreHomeomorph hA).apply_symm_apply (D i z))
  have hEq (i j : ι) (z w : Δ) : L i z = L j w ↔ d i z.val = d j w.val :=
    ⟨fun he ↦ (hProj i z).symm.trans ((congrArg
      (fun x : MaterialCutOpen (F.finalFace f) ↦ complexToSchoenfliesPlane (F.chart f x.project.val))
        he).trans (hProj j w)),
      fun he ↦ congrArg (fun y : ↥C.K.space ↦ (H y).val) (Subtype.ext he)⟩
  refine ⟨L,fun i ↦ (hCont i).isClosedEmbedding
    (fun z w he ↦ (hD i).injective ((hEq i i z w).mp he)),?_,hProj,hEq,?_⟩
  · apply Subset.antisymm
    · rintro _ hx
      obtain ⟨i,z,rfl⟩ := mem_iUnion.mp hx
      exact (H (D i z)).property
    · intro x hx
      obtain ⟨y,hy⟩ := H.surjective ⟨x,hx⟩
      have h : y.val ∈ ⋃ i, d i '' Δ := hCover.symm ▸ y.property
      obtain ⟨i,z,hz,hzy⟩ := mem_iUnion.mp h
      have hDy : D i ⟨z,hz⟩ = y := Subtype.ext hzy
      exact mem_iUnion.mpr ⟨i,⟨⟨z,hz⟩,congrArg Subtype.val ((congrArg H hDy).trans hy)⟩⟩
  · intro i z t
    exact C.coreHomeomorph_symm_eq_innerRing hA (D i z) t

end LeanGeometry.Ilmanen1995.MarkedNativeChordCore
