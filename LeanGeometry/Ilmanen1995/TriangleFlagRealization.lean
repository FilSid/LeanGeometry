module

public import LeanGeometry.Ilmanen1995.ReferenceTriangleFlags
public import LeanGeometry.Ilmanen1995.TriangleFlagComplex
import Mathlib.Tactic.FunProp

/-! # The intrinsic barycentric encoding of each closed triangle -/

namespace LeanGeometry.Ilmanen1995.TriangleFlagIncidence

open BigOperators Function Geometry Set Topology

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle

variable {V E T : Type*} [Finite V] [Finite E] [Finite T] (C : TriangleFlagIncidence V E T)

local notation "L" => V ⊕ (E ⊕ T)
local notation "Pt" => L → ℝ
local notation "Flag" => T × (Fin 3 × Bool)

/-- Continuous barycentric encoding of a whole original reference
triangle into the common flag complex. The three colors have precisely
the old vertex, edge and triangle labels. -/
@[expose] public noncomputable def encodeTriangle (t : T) (z : Plane) : Pt :=
  referenceFlagCenterWeight z • labelPoint (Sum.inr (Sum.inr t)) +
    (∑ i : Fin 3, referenceFlagEdgeWeight z i • labelPoint (Sum.inr (Sum.inl (C.edge t i)))) +
    ∑ i : Fin 3, referenceFlagVertexWeight z i • labelPoint (Sum.inl (C.vertex t i))

public theorem continuous_encodeTriangle (t : T) : Continuous (C.encodeTriangle t) := by
  have hWeight (i : Fin 3) : Continuous (fun z ↦ referenceTriangleWeight z i) := by
    fin_cases i
    · change Continuous (fun z : Plane ↦ 1-z.1-z.2)
      fun_prop
    · exact continuous_fst
    · exact continuous_snd
  have hMin : Continuous referenceFlagMinimum :=
    (hWeight 0).min ((hWeight 1).min (hWeight 2))
  have hCenter : Continuous referenceFlagCenterWeight := continuous_const.mul hMin
  have hEdge (i : Fin 3) : Continuous (fun z ↦ referenceFlagEdgeWeight z i) :=
    continuous_const.mul (((hWeight i).min (hWeight (finRotate 3 i))).sub hMin)
  have hVertex (i : Fin 3) : Continuous (fun z ↦ referenceFlagVertexWeight z i) :=
    ((hWeight i).sub ((hWeight _).max (hWeight _))).max continuous_const
  unfold encodeTriangle
  exact ((hCenter.smul continuous_const).add
    (continuous_finsetSum _ fun i _ ↦ (hEdge i).smul continuous_const)).add
      (continuous_finsetSum _ fun i _ ↦ (hVertex i).smul continuous_const)

/-- Affine parameterization of the real coordinate simplex of one
flag, in the same order as its material reference triangle. -/
@[expose] public noncomputable def flagAffine (p : Flag) (z : Plane) : Pt :=
  (1-z.1-z.2) • labelPoint (C.flagVertex p 0) +
    z.1 • labelPoint (C.flagVertex p 1) + z.2 • labelPoint (C.flagVertex p 2)

/-- The global encoding restricts to the affine map on the exact flag
simplex. Thus distinct flag descriptions of an original chart require
no new equality or continuity assumption on that chart. -/
public theorem encodeTriangle_flag (p : Flag) {z : Plane} (hz : z ∈ Δ) :
    C.encodeTriangle p.1 (referenceFlagTriangle p.2.1 p.2.2 z) = C.flagAffine p z := by
  classical
  obtain ⟨hC,hE,hV⟩ := referenceFlagWeights_on_flag p.2.1 p.2.2 hz
  unfold encodeTriangle flagAffine
  rw [hC]
  simp_rw [hE,hV]
  let bp : L ↪ Pt := labelPoint
  have h₁ : (∑ i : Fin 3, (if i = p.2.1 then z.1 else 0) •
        bp (Sum.inr (Sum.inl (C.edge p.1 i)))) =
      z.1 • bp (Sum.inr (Sum.inl (C.edge p.1 p.2.1))) := by
    simp [ite_smul]
  have h₀ : (∑ i : Fin 3, (if i = referenceFlagCornerIndex p.2.1 p.2.2 then 1-z.1-z.2 else 0) •
        bp (Sum.inl (C.vertex p.1 i))) =
      (1-z.1-z.2) • bp (Sum.inl (C.localEndpoint p)) := by
    simp [ite_smul,referenceFlagCornerIndex,localEndpoint]
  rw [h₁,h₀]
  change _ = (1-z.1-z.2) • bp (Sum.inl (C.localEndpoint p)) +
    z.1 • bp (Sum.inr (Sum.inl (C.edge p.1 p.2.1))) +
    z.2 • bp (Sum.inr (Sum.inr p.1))
  abel

omit [Finite V] [Finite E] [Finite T] in
private theorem flagVertex_injective (p : Flag) : Injective (C.flagVertex p) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [flagVertex] at h ⊢

/-- The geometric flag chart covers exactly the prescribed simplex in
the finite abstract incidence realization. -/
public theorem flagAffine_image_eq_hull (p : Flag) :
    C.flagAffine p '' Δ = convexHull ℝ (C.flagFace p : Set Pt) := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let q := labelPoint ∘ C.flagVertex p
  have hq : AffineIndependent ℝ q :=
    (Pi.basisFun ℝ L).linearIndependent.affineIndependent.comp_embedding
      ⟨C.flagVertex p,C.flagVertex_injective p⟩
  obtain ⟨H,hH⟩ := exists_standardCoordinateTriangle_homeomorph_convexHull q hq
  have hRange : range q = (C.flagFace p : Set Pt) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      change labelPoint (C.flagVertex p i) ∈ ((C.flagLabels p).map labelPoint : Finset Pt)
      apply Finset.mem_map.mpr
      exact ⟨C.flagVertex p i,by fin_cases i <;> simp [flagVertex,flagLabels],rfl⟩
    · intro hz
      change z ∈ ((C.flagLabels p).map labelPoint : Finset Pt) at hz
      obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hz
      simp only [flagLabels,Finset.mem_insert,Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
  rw [← hRange]
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    have he : (H ⟨y,hy⟩).val = C.flagAffine p y := hH ⟨y,hy⟩
    exact he ▸ (H ⟨y,hy⟩).property
  · intro hz
    let y := H.symm ⟨z,hz⟩
    refine ⟨y.val,y.property,?_⟩
    exact (hH y).symm.trans (congrArg Subtype.val (H.apply_symm_apply ⟨z,hz⟩))

/-- Encoding all old triangle charts fills the entire finite flag
complex. No additional restriction on the original cut is imposed. -/
public theorem iUnion_encodeTriangle_eq_space :
    (⋃ t : T, C.encodeTriangle t '' Δ) = C.complex.space := by
  rw [C.space_eq_iUnion_flags]
  apply subset_antisymm
  · intro x hx
    obtain ⟨t,z,hz,rfl⟩ := mem_iUnion.mp hx
    have h := iUnion_referenceFlagTriangles.symm ▸ hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    obtain ⟨b,y,hy,rfl⟩ := mem_iUnion.mp hi
    have hRead := C.encodeTriangle_flag (t,i,b) hy
    change C.encodeTriangle t (referenceFlagTriangle i b y) = _ at hRead
    exact mem_iUnion.mpr ⟨(t,i,b),C.flagAffine_image_eq_hull (t,i,b) ▸
      ⟨y,hy,hRead.symm⟩⟩
  · intro x hx
    obtain ⟨⟨t,i,b⟩,hp⟩ := mem_iUnion.mp hx
    obtain ⟨z,hz,rfl⟩ := (C.flagAffine_image_eq_hull (t,i,b)).symm ▸ hp
    have hm : referenceFlagTriangle i b z ∈ Δ :=
      iUnion_referenceFlagTriangles ▸ mem_iUnion.mpr ⟨i,mem_iUnion.mpr
        ⟨b,mem_image_of_mem _ hz⟩⟩
    exact mem_iUnion.mpr ⟨t,referenceFlagTriangle i b z,hm,C.encodeTriangle_flag (t,i,b) hz⟩

end LeanGeometry.Ilmanen1995.TriangleFlagIncidence
