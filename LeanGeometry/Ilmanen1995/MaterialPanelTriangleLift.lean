module

public import LeanGeometry.Ilmanen1995.MaterialAnnularPanelLift
public import LeanGeometry.Ilmanen1995.TriangleStokes

/-! # Lifting analytic triangle charts to the corresponding labelled panel -/

namespace LeanGeometry.Ilmanen1995

open Function Set Topology Schoenflies
open scoped unitInterval

local notation "S¹" => AddCircle (1 : ℝ)
local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle
local notation "Q" => Schoenflies.Plane

/-- A physical triangulation of a single panel lifts to closed material
triangle embeddings by the panel's own inverse. Every cross-face equality
of closed parameters is preserved and reflected on that panel. This use of
the actual panel identification retains its original zero-depth labels. -/
public theorem exists_materialPanel_triangleLifts
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    (A : S¹ × I → X) {K : Set S¹} {T : Set ℂ} (p : X → Q)
    (H : ↥T ≃ₜ ↥(materialAnnulusOver A K))
    (hRead : ∀ z : ↥T, p (H z).val = complexToSchoenfliesPlane z.val)
    (d : ι → Plane → ℂ)
    (hD : ∀ i, IsClosedEmbedding (fun z : Δ ↦ d i z.val))
    (hCover : (⋃ i, d i '' Δ) = T) :
    ∃ L : ι → Δ → X,
      (∀ i, IsClosedEmbedding (L i)) ∧ (⋃ i, range (L i)) = materialAnnulusOver A K ∧
      (∀ i z, p (L i z) = complexToSchoenfliesPlane (d i z.val)) ∧
      (∀ i j z w, L i z = L j w ↔ d i z.val = d j w.val) ∧
      ∀ i z (v : ↥T), L i z = (H v).val ↔ d i z.val = v.val := by
  have hMem (i : ι) (z : Δ) : d i z.val ∈ T :=
    hCover ▸ mem_iUnion.mpr ⟨i,mem_image_of_mem _ z.property⟩
  let F (i : ι) (z : Δ) : ↥T := ⟨d i z.val,hMem i z⟩
  let L (i : ι) (z : Δ) : X := (H (F i z)).val
  have hCont (i : ι) : Continuous (L i) :=
    continuous_subtype_val.comp (H.continuous.comp ((hD i).continuous.subtype_mk _))
  have hC (i j : ι) (z w : Δ) : L i z = L j w ↔ d i z.val = d j w.val := by
    constructor
    · intro h
      exact congrArg Subtype.val (H.injective (Subtype.ext h))
    · intro h
      exact congrArg (fun x : ↥T ↦ (H x).val) (Subtype.ext h)
  have hCover' : (⋃ i, range (L i)) = materialAnnulusOver A K := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i,z,rfl⟩ := mem_iUnion.mp hx
      exact (H (F i z)).property
    · intro x hx
      obtain ⟨v,hv⟩ := H.surjective ⟨x,hx⟩
      have h : v.val ∈ ⋃ i, d i '' Δ := hCover.symm ▸ v.property
      obtain ⟨i,z,hz,hzv⟩ := mem_iUnion.mp h
      have hF : F i ⟨z,hz⟩ = v := Subtype.ext hzv
      exact mem_iUnion.mpr ⟨i,⟨⟨z,hz⟩,congrArg Subtype.val ((congrArg H hF).trans hv)⟩⟩
  let : CompactSpace Δ := isCompact_iff_compactSpace.mp isCompact_standardCoordinateTriangle
  refine ⟨L,fun i ↦ (hCont i).isClosedEmbedding
    (fun z w h ↦ (hD i).injective ((hC i i z w).mp h)),hCover',
    fun i z ↦ hRead (F i z),hC,?_⟩
  intro i z v
  constructor
  · intro h
    exact congrArg Subtype.val (H.injective (Subtype.ext h))
  · intro h
    exact congrArg (fun x : ↥T ↦ (H x).val) (Subtype.ext h)

/-- A prescribed physical edge shared by two faces lifts to precisely the
same closed material edge with its given parameterization. This applies
to the shared diagonal, for which the two parameter traversals are opposite. -/
public theorem materialPanel_triangleLifts_inter_of_edge
    {X : Type*} (d₀ d₁ : Δ → ℂ) (L₀ L₁ : Δ → X)
    (hEq : ∀ z w, L₀ z = L₁ w ↔ d₀ z = d₁ w) (edge : I → Δ)
    (hInter : range d₀ ∩ range d₁ = range (d₀ ∘ edge)) :
    range L₀ ∩ range L₁ = range (L₀ ∘ edge) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨z,rfl⟩,⟨w,hw⟩⟩
    have hq : d₀ z = d₁ w := (hEq z w).mp hw.symm
    have hq' : d₀ z ∈ range d₀ ∩ range d₁ := ⟨mem_range_self _,⟨w,hq.symm⟩⟩
    obtain ⟨t,ht⟩ := hInter ▸ hq'
    exact ⟨t,((hEq (edge t) w).mpr (ht.trans hq)).trans hw⟩
  · rintro _ ⟨t,rfl⟩
    have hq : d₀ (edge t) ∈ range d₀ ∩ range d₁ := hInter.symm ▸ mem_range_self t
    obtain ⟨w,hw⟩ := hq.2
    exact ⟨mem_range_self (edge t),⟨w,((hEq (edge t) w).mpr hw.symm).symm⟩⟩

end LeanGeometry.Ilmanen1995
