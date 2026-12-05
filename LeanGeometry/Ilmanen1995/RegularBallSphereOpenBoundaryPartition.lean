module

public import LeanGeometry.Ilmanen1995.RegularBallSphereEdgeArclength
public import LeanGeometry.Ilmanen1995.RegularBallClosedTriangleIncidence

/-! # The actual open boundary sides partition the regular sphere off mesh vertices -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Function Set
open scoped unitInterval

local notation "Plane" => ℝ × ℝ
local notation "J°" => Ioo (0 : ℝ) 1
local notation "Half" => Ico (0 : ℝ) 1

variable {M E A : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  {D : RegularBallCoordinateArrangement S y r}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {k : ℕ} {path : A → I → M} {d : RegularBallSharedChordData F k path}
  (C : IndexedRegularBallCut d)

private theorem shoreParameter_mem_open (rev : Bool) (t : I) (ht : t.val ∈ J°) :
    (shoreParameter rev t).val ∈ J° := by
  cases rev
  · exact ht
  · exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩

/-- Use the very same open material triangle edges as in the Gauss–Bonnet
boundary integral. Canonical half-open rank uniqueness makes their open
images pairwise disjoint, and the vertices are the only omitted points
of the material sphere. The actual closed incidence forbids a mesh
vertex in the strict interior of one of these sides. -/
public theorem IndexedRegularBallCut.sphereOpenBoundary_materialEdge_partition_of_readout
    {EI EB : Type*} (mesh : C.ClosedSideIncidence EI EB) (read : EB → I → M)
    (hRead : ∀ e : EB, ∃ rev : Bool, ∀ t : I,
      let a := mesh.sides.symm (.inr e)
      C.materialFace a.1 (closedCoordinateTriangleSide a.2 t).val = read e (shoreParameter rev t))
    (hCover : (⋃ e, range (read e)) = S.position ⁻¹' Metric.sphere y r)
    (hRanks : Injective (fun q : EB × Half ↦
      read q.1 ⟨q.2.val,q.2.property.1,q.2.property.2.le⟩)) :
    let side (e : EB) := mesh.sides.symm (.inr e)
    let sphere := S.position ⁻¹' Metric.sphere y r
    (∀ e, MapsTo (C.materialEdge (side e)) J° sphere) ∧
      Pairwise (Disjoint on fun e ↦ C.materialEdge (side e) '' J°) ∧
      (range C.cornerPoint).Countable ∧
      (⋃ e, C.materialEdge (side e) '' J°) = sphere \ range C.cornerPoint := by
  intro side sphere
  let c (e : EB) := C.materialEdge (side e)
  have hLevel (e : EB) : MapsTo (c e) J° sphere := by
    intro t ht
    exact mesh.boundary e ⟨t,ht.1.le,ht.2.le⟩
  have hForward (e : EB) (t : ℝ) (ht : t ∈ J°) : ∃ u : Half,
      c e t = read e ⟨u.val,u.property.1,u.property.2.le⟩ := by
    obtain ⟨rev,he⟩ := hRead e
    let s : I := ⟨t,ht.1.le,ht.2.le⟩
    let u := shoreParameter rev s
    have hu := shoreParameter_mem_open rev s ht
    refine ⟨⟨u.val,hu.1.le,hu.2⟩,?_⟩
    exact (he s).trans (congrArg (read e) (Subtype.ext rfl))
  have hDisjoint : Pairwise (Disjoint on fun e ↦ c e '' J°) := by
    intro e f hne
    apply Set.disjoint_left.mpr
    rintro x ⟨t,ht,htx⟩ ⟨u,hu,hux⟩
    obtain ⟨a,ha⟩ := hForward e t ht
    obtain ⟨b,hb⟩ := hForward f u hu
    have hab : (e,a) = (f,b) := hRanks (ha.symm.trans (htx.trans (hux.symm.trans hb)))
    exact hne (congrArg Prod.fst hab)
  have hNoVertex (e : EB) (t : ℝ) (ht : t ∈ J°) : c e t ∉ range C.cornerPoint := by
    rintro ⟨⟨a,i⟩,he⟩
    have hcorner : C.materialFace a (referenceTriangleCorner (i+1)) = c e t := he
    obtain ⟨j,hj⟩ := C.corner_incident_of_closedSides mesh a (i+1) (side e).1
      (coordinateTriangleEdge_mem (side e).2 ⟨ht.1.le,ht.2.le⟩) hcorner.symm
    exact strictSide_ne_referenceCorner (side e).2 j ht hj
  refine ⟨hLevel,hDisjoint,(finite_range C.cornerPoint).countable,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨e,t,ht,rfl⟩ := mem_iUnion.mp hx
    exact ⟨hLevel e ht,hNoVertex e t ht⟩
  · intro hx
    have hxRead : x ∈ ⋃ e, range (read e) := hCover.symm ▸
      (show x ∈ S.position ⁻¹' Metric.sphere y r from hx.1)
    obtain ⟨e,t,ht⟩ := mem_iUnion.mp hxRead
    obtain ⟨rev,he⟩ := hRead e
    let u := shoreParameter rev t
    have hValue : c e u.val = x :=
      (he u).trans ((congrArg (read e) (shoreParameter_involutive rev t)).trans ht)
    have hZero : u.val ≠ 0 := by
      intro hu
      apply hx.2
      refine ⟨((side e).1,(side e).2-1),?_⟩
      change C.materialFace (side e).1 (referenceTriangleCorner ((side e).2-1+1)) = x
      rw [sub_add_cancel]
      simpa only [c,IndexedRegularBallCut.materialEdge,comp_apply,hu,coordinateTriangleEdge_end_zero]
        using hValue
    have hOne : u.val ≠ 1 := by
      intro hu
      apply hx.2
      refine ⟨((side e).1,(side e).2),?_⟩
      change C.materialFace (side e).1 (referenceTriangleCorner ((side e).2+1)) = x
      simpa only [c,IndexedRegularBallCut.materialEdge,comp_apply,hu,coordinateTriangleEdge_end_one]
        using hValue
    exact mem_iUnion.mpr ⟨e,u.val,⟨lt_of_le_of_ne u.property.1 hZero.symm,
      lt_of_le_of_ne u.property.2 hOne⟩,hValue⟩

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
