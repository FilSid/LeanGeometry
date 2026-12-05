module

public import LeanGeometry.Ilmanen1995.TriangleFlagRealization
import Mathlib.Topology.ContinuousMap.Basic

/-! # The closed quotient comparison for affine inner flag coordinates -/

namespace LeanGeometry.Ilmanen1995.TriangleFlagIncidence

open Function Geometry Set Topology

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle

variable {V E T : Type*} [Finite V] [Finite E] [Finite T] (C : TriangleFlagIncidence V E T)

local notation "L" => V ⊕ (E ⊕ T)
local notation "Pt" => L → ℝ

/-- A finite material triangle cover having the same point fibers as
the explicit flag encoding is realized by the flag complex. The
homeomorphism reads the actual material chart at every closed
reference point, so the quotient is on the closed material cut. -/
public theorem exists_homeomorph_flagComplex_of_materialFibers
    {M : Type*} [TopologicalSpace M] [T2Space M] (A : Set M)
    (p : T → Δ → M) (hp : ∀ t, Continuous (p t))
    (hA : (⋃ t, range (p t)) = A)
    (hFiber : ∀ i j (z w : Δ),
      C.encodeTriangle i z.val = C.encodeTriangle j w.val ↔ p i z = p j w) :
    ∃ H : C.complex.space ≃ₜ A, ∀ i (z : Δ),
      ∀ h : C.encodeTriangle i z.val ∈ C.complex.space,
        (H ⟨C.encodeTriangle i z.val,h⟩).val = p i z := by
  let X := T × Δ
  have hEnc : ∀ t (z : Δ), C.encodeTriangle t z.val ∈ C.complex.space :=
    fun t z ↦ C.iUnion_encodeTriangle_eq_space ▸ mem_iUnion.mpr ⟨t,mem_image_of_mem _ z.property⟩
  let enc (x : X) : C.complex.space := ⟨C.encodeTriangle x.1 x.2.val,hEnc x.1 x.2⟩
  let mat (x : X) : A := ⟨p x.1 x.2,hA ▸ mem_iUnion.mpr ⟨x.1,mem_range_self x.2⟩⟩
  have hSenc : Surjective enc := by
    intro z
    have hz : z.val ∈ ⋃ t, C.encodeTriangle t '' Δ := by
      rw [C.iUnion_encodeTriangle_eq_space]
      exact z.property
    obtain ⟨t,w,hw,he⟩ := mem_iUnion.mp hz
    exact ⟨(t,⟨w,hw⟩),Subtype.ext he⟩
  have hSmat : Surjective mat := by
    intro z
    have hz : z.val ∈ ⋃ t, range (p t) := by rw [hA]; exact z.property
    obtain ⟨t,w,hw⟩ := mem_iUnion.mp hz
    exact ⟨(t,w),Subtype.ext hw⟩
  let Sx := Σ _ : T, Δ
  let : CompactSpace Δ := isCompact_iff_compactSpace.mp isCompact_standardCoordinateTriangle
  let proj (x : Sx) : C.complex.space := enc (x.1,x.2)
  let read (x : Sx) : A := mat (x.1,x.2)
  have hpC : Continuous proj := continuous_sigma fun t ↦
    ((C.continuous_encodeTriangle t).comp continuous_subtype_val).subtype_mk _
  have hrC : Continuous read := continuous_sigma fun t ↦ (hp t).subtype_mk _
  have hpS : Surjective proj := fun z ↦ by obtain ⟨x,h⟩ := hSenc z; exact ⟨⟨x.1,x.2⟩, h⟩
  have hrS : Surjective read := fun z ↦ by obtain ⟨x,h⟩ := hSmat z; exact ⟨⟨x.1,x.2⟩, h⟩
  have hK (x y : Sx) : proj x = proj y ↔ read x = read y := by
    exact ⟨fun he ↦ Subtype.ext ((hFiber _ _ _ _).mp (congrArg Subtype.val he)),
      fun he ↦ Subtype.ext ((hFiber _ _ _ _).mpr (congrArg Subtype.val he))⟩
  let K := Setoid.ker proj
  have hQ : IsQuotientMap proj := hpC.isClosedMap.isQuotientMap hpC hpS
  let e : Quotient K ≃ₜ C.complex.space := hQ.homeomorph (f := ⟨proj,hpC⟩)
  let g : Quotient K → A := Quotient.lift read (fun x y h ↦ (hK x y).mp h)
  have hg : Continuous g := hrC.quotient_lift _
  have hgb : Bijective g := by
    constructor
    · intro x y h
      obtain ⟨a,rfl⟩ := Quotient.exists_rep x
      obtain ⟨b,rfl⟩ := Quotient.exists_rep y
      exact Quotient.sound ((hK a b).mpr h)
    · intro x
      obtain ⟨y,hy⟩ := hrS x
      exact ⟨Quotient.mk K y,hy⟩
  let gHome : Quotient K ≃ₜ A := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective g hgb) hg
  refine ⟨e.symm.trans gHome,?_⟩
  intro i z h
  let x : Sx := ⟨i,z⟩
  have hx : e (Quotient.mk K x) = ⟨C.encodeTriangle i z.val,h⟩ := rfl
  rw [← hx]
  change (gHome (e.symm (e (Quotient.mk K x)))).val = _
  rw [e.symm_apply_apply]
  rfl

end LeanGeometry.Ilmanen1995.TriangleFlagIncidence
