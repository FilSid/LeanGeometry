module

public import LeanGeometry.Ilmanen1995.RegularBallInverseSphereSides
import LeanGeometry.Ilmanen1995.TriangleReferenceStrata

/-! # Exact incidence of spherical child endpoints with actual boundary vertices -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Function Set
open scoped unitInterval

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle
local notation "R" => referenceTriangleCorner

variable {M E A : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  {D : RegularBallCoordinateArrangement S y r}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {k : ℕ} {path : A → I → M} {d : RegularBallSharedChordData F k path}
  (C : IndexedRegularBallCut d)

private theorem materialFace_injective_closed (i : C.Triangle) :
    InjOn (C.materialFace i) Δ := by
  intro x hx z hz he
  let a := S.charts (C.idx i.1)
  have h (w : Plane) (hw : w ∈ Δ) : a (C.materialFace i w) = C.coordinates i w := by
    have ht := C.in_target i.1 i.2 hw
    change a (S.inverse (C.idx i.1) ((C.pieces i.1).chart i.2 w)) =
      (C.pieces i.1).chart i.2 w
    rw [S.inverse_eq _ ht,a.right_inv ht]
  exact (C.pieces i.1).injOn i.2 hx hz
    ((h x hx).symm.trans ((congrArg a he).trans (h z hz)))

private theorem referenceCorner_mem (j : Fin 3) : R j ∈ Δ := by
  rw [← coordinateTriangleEdge_end_zero]
  exact coordinateTriangleEdge_mem j ⟨le_rfl,zero_le_one⟩

/-- With geometric conformity of the actual triangle vertices, the
forward tails of the physical sphere children enumerate every material
boundary vertex exactly once. No vertex lies at a strict inner parameter
of any of the recorded boundary sides. -/
public theorem IndexedRegularBallCut.exists_canonicalSphereEndpointEquiv
    {EI EB : Type*} (sides : C.Triangle × Fin 3 ≃ (EI × Fin 2) ⊕ EB)
    (read : EB → I → M)
    (hRead : ∀ e : EB, ∃ rev : Bool, ∀ t : I,
      let a := sides.symm (.inr e)
      C.materialFace a.1 (closedCoordinateTriangleSide a.2 t).val =
        read e (shoreParameter rev t))
    (incident : ∀ v i, C.vertexPoint v ∈ C.materialFace i '' Δ →
      ∃ j, C.materialFace i (R j) = C.vertexPoint v)
    (hCover : (⋃ e, range (read e)) = S.position ⁻¹' Metric.sphere y r)
    (hInj : Injective (fun e ↦ read e 0))
    (next : Equiv.Perm EB) (hNext : ∀ e, read e 1 = read (next e) 0) :
    ∃ tail : EB ≃ C.BoundaryVertex,
      (∀ e, (tail e).val = read e 0 ∧ (tail (next e)).val = read e 1) ∧
      ∀ (e : EB) (t : I), t.val ∈ Ioo 0 1 → read e t ∉ range C.cornerPoint := by
  classical
  have hSphere (e : EB) (t : I) : read e t ∈ S.position ⁻¹' Metric.sphere y r :=
    hCover ▸ mem_iUnion.mpr ⟨e,mem_range_self t⟩
  have hTar (e : EB) (t : I) :
      ∃ u : I, ∃ rev : Bool, u = shoreParameter rev t ∧
        let a := sides.symm (.inr e)
        C.materialFace a.1 (closedCoordinateTriangleSide a.2 u).val = read e t := by
    obtain ⟨rev,h⟩ := hRead e
    refine ⟨shoreParameter rev t,rev,rfl,?_⟩
    have ht := h (shoreParameter rev t)
    dsimp only at ht
    rw [shoreParameter_involutive rev t] at ht
    exact ht
  have hStart (e : EB) : read e 0 ∈ range C.cornerPoint := by
    obtain ⟨u,rev,rfl,he⟩ := hTar e 0
    let a := sides.symm (.inr e)
    change C.materialFace a.1 (closedCoordinateTriangleSide a.2 (shoreParameter rev 0)).val =
      read e 0 at he
    cases rev
    · refine ⟨(a.1,a.2-1),?_⟩
      change C.materialFace a.1 (R (a.2-1+1)) = read e 0
      rw [sub_add_cancel]
      change C.materialFace a.1 (coordinateTriangleEdge a.2 (0 : ℝ)) = read e 0 at he
      simpa only [coordinateTriangleEdge_end_zero] using he
    · refine ⟨(a.1,a.2),?_⟩
      change C.materialFace a.1 (R (a.2+1)) = read e 0
      rw [show shoreParameter true (0 : I) = 1 from unitInterval.symm_zero] at he
      change C.materialFace a.1 (coordinateTriangleEdge a.2 (1 : ℝ)) = read e 0 at he
      simpa only [coordinateTriangleEdge_end_one] using he
  have hNo (e : EB) (t : I) (ht : t.val ∈ Ioo 0 1) :
      read e t ∉ range C.cornerPoint := by
    intro hPoint
    obtain ⟨u,rev,hu,he⟩ := hTar e t
    let a := sides.symm (.inr e)
    let v : C.BoundaryVertex := ⟨read e t,hPoint,hSphere e t⟩
    obtain ⟨j,hj⟩ := incident (.inr v) a.1
      (show read e t ∈ C.materialFace a.1 '' Δ from
        ⟨_,(closedCoordinateTriangleSide a.2 u).property,he⟩)
    have hEq : (closedCoordinateTriangleSide a.2 u).val = R j :=
      materialFace_injective_closed C a.1 (closedCoordinateTriangleSide a.2 u).property
        (referenceCorner_mem j) (he.trans hj.symm)
    have hU : u.val ∈ Ioo 0 1 := by
      rw [hu]
      cases rev
      · exact ht
      · exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
    exact strictSide_ne_referenceCorner a.2 j hU hEq
  let tail (e : EB) : C.BoundaryVertex := ⟨read e 0,hStart e,hSphere e 0⟩
  have hT : Bijective tail := by
    constructor
    · intro e f he
      exact hInj (congrArg Subtype.val he)
    · intro v
      obtain ⟨e,t,ht⟩ := mem_iUnion.mp (show v.val ∈ ⋃ e, range (read e) from hCover.symm ▸ v.property.2)
      by_cases h0 : t = 0
      · subst t
        exact ⟨e,Subtype.ext ht⟩
      by_cases h1 : t = 1
      · subst t
        exact ⟨next e,Subtype.ext ((hNext e).symm.trans ht)⟩
      have ht' : t.val ∈ Ioo 0 1 :=
        ⟨lt_of_le_of_ne t.property.1 (fun he ↦ h0 (Subtype.ext he.symm)),
          lt_of_le_of_ne t.property.2 (fun he ↦ h1 (Subtype.ext he))⟩
      exact (hNo e t ht' (ht.symm ▸ v.property.1)).elim
  exact ⟨Equiv.ofBijective tail hT,fun e ↦ ⟨rfl,(hNext e).symm⟩,hNo⟩

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
