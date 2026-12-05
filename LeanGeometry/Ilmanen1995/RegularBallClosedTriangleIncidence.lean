module

public import LeanGeometry.Ilmanen1995.RegularBallMaterialDirections
public import LeanGeometry.Ilmanen1995.TriangleReferenceStrata
public import LeanGeometry.Ilmanen1995.SynchronizedChordNodes
import all LeanGeometry.Ilmanen1995.RegularBallMaterialDirections
import all LeanGeometry.Ilmanen1995.TriangleTangentCones
import Mathlib.Tactic.FinCases

/-! # Exact intersections of actual material triangles away from their corners -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function Set Topology
open scoped unitInterval

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle

variable {M E A : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  {D : RegularBallCoordinateArrangement S y r}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {k : ℕ} {path : A → I → M} {d : RegularBallSharedChordData F k path}
  (C : IndexedRegularBallCut d)

omit [T2Space M] in
/-- Each actual closed material triangle is injectively parametrized. -/
public theorem IndexedRegularBallCut.materialFace_injOn (i : C.Triangle) :
    InjOn (C.materialFace i) Δ := by
  intro z hz w hw he
  have hzT : C.coordinates i z ∈ (S.charts (C.idx i.1)).target := C.in_target i.1 i.2 hz
  have hwT : C.coordinates i w ∈ (S.charts (C.idx i.1)).target := C.in_target i.1 i.2 hw
  change S.inverse (C.idx i.1) (C.coordinates i z) = S.inverse (C.idx i.1) (C.coordinates i w) at he
  rw [S.inverse_eq _ hzT,S.inverse_eq _ hwT] at he
  exact (C.pieces i.1).injOn i.2 hz hw ((S.charts _).symm.injOn hzT hwT he)

omit [T2Space M] in
/-- A point in an open material triangle cannot occur anywhere in another
closed material triangle. -/
public theorem IndexedRegularBallCut.triangle_eq_of_mem_open_and_closed {i j : C.Triangle}
    {x : M} (hi : x ∈ C.materialFace i '' interior Δ)
    (hj : x ∈ C.materialFace j '' Δ) : i = j := by
  by_contra hne
  obtain ⟨z,hz,rfl⟩ := hj
  have hzC : z ∈ closure (interior Δ) := closure_interior_standardTriangle.symm ▸ hz
  have hF := materialFace_continuousAt C j hz
  have hFreq : ∃ᶠ u in 𝓝 z, u ∈ interior Δ := mem_closure_iff_frequently.mp hzC
  have hNear := hF.eventually ((C.isOpen_materialFace_image_interior i).eventually_mem hi)
  obtain ⟨u,hu,hu'⟩ := (hFreq.and_eventually hNear).exists
  exact disjoint_left.mp (C.disjoint_materialInteriors hne) hu' (mem_image_of_mem _ hu)

private theorem exists_mem_nonzero_of_isOpen {L : Plane →L[ℝ] ℝ} (hL : ∃ w, 0 < L w)
    {U : Set Plane} (hU : IsOpen U) (hUne : U.Nonempty) : ∃ v ∈ U, L v ≠ 0 := by
  obtain ⟨u,hu⟩ := hUne
  by_cases h : L u = 0
  · obtain ⟨w,hw⟩ := hL
    have hNear := (vertexRay_tendsto u w).eventually (hU.eventually_mem hu)
    have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t,htU,ht⟩ := (hNear.and hPos).exists
    refine ⟨u+t • w,htU,?_⟩
    rw [map_add,map_smul,h,zero_add,smul_eq_mul]
    exact (mul_pos ht hw).ne'
  · exact ⟨u,hu,h⟩

omit [T2Space M] in
private theorem not_two_materialInteriorRays {i j : C.Triangle} (hne : i ≠ j)
    (n : ℕ) (x : M) (u : Plane)
    (hi : C.IsInteriorRay i n x u) (hj : C.IsInteriorRay j n x u) : False := by
  obtain ⟨_,hp,hq⟩ := (hi.and hj).exists
  exact disjoint_left.mp (C.disjoint_materialInteriors hne) hp hq

omit [T2Space M] in
/-- If two distinct side occurrences meet at strictly open parameters,
every triangle containing that material point is one of the two. -/
public theorem IndexedRegularBallCut.triangle_eq_of_mem_paired_openSides
    (a b : C.Triangle × Fin 3) (hab : a ≠ b) {s t : ℝ}
    (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1)
    (hPair : C.materialFace a.1 (coordinateTriangleEdge a.2 s) =
      C.materialFace b.1 (coordinateTriangleEdge b.2 t))
    (i : C.Triangle) {z : Plane} (hz : z ∈ Δ)
    (hi : C.materialFace i z = C.materialFace a.1 (coordinateTriangleEdge a.2 s)) :
    i = a.1 ∨ i = b.1 := by
  have ha : coordinateTriangleEdge a.2 s ∈ Δ := coordinateTriangleEdge_mem _ ⟨hs.1.le,hs.2.le⟩
  have hb : coordinateTriangleEdge b.2 t ∈ Δ := coordinateTriangleEdge_mem _ ⟨ht.1.le,ht.2.le⟩
  have hne : a.1 ≠ b.1 := by
    rcases a with ⟨p,l⟩
    rcases b with ⟨q,m⟩
    intro h
    change p = q at h
    subst q
    exact hab (Prod.ext rfl ((strictSide_eq_iff hs).mp (C.materialFace_injOn p ha hb hPair)).1)
  by_contra! h
  let x := C.materialFace a.1 (coordinateTriangleEdge a.2 s)
  obtain ⟨j,hx⟩ := S.cover x
  obtain ⟨L,hL,hLeft⟩ := C.exists_open_materialSideHalfplane a.1 a.2 j hs hx
  obtain ⟨K,hK,hRight⟩ := C.exists_open_materialSideHalfplane b.1 b.2 j ht (hPair ▸ hx)
  have hRight' (u : Plane) (hk : 0 < K u) : C.IsInteriorRay b.1 j x u := by
    change C.IsInteriorRay b.1 j (C.materialFace a.1 (coordinateTriangleEdge a.2 s)) u
    rw [hPair]
    exact hRight u hk
  have hSep (u : Plane) (hl : 0 < L u) (hk : 0 < K u) : False :=
    not_two_materialInteriorRays C hne j x u (hLeft u hl) (hRight' u hk)
  obtain ⟨U,hU,hUn,hR⟩ := C.exists_open_materialInteriorDirections i j hz (hi.symm ▸ hx)
  obtain ⟨u,hu,huL⟩ := exists_mem_nonzero_of_isOpen hL hU hUn
  have hir : C.IsInteriorRay i j x u := by
    change C.IsInteriorRay i j (C.materialFace a.1 (coordinateTriangleEdge a.2 s)) u
    rw [← hi]
    exact hR u hu
  rcases lt_or_gt_of_ne huL with hn | hp
  · have hkr := (opposite_sign_of_disjoint_positive_halfplanes hL hK hSep u).2.mp hn
    exact not_two_materialInteriorRays C h.2 j x u hir (hRight' u hkr)
  · exact not_two_materialInteriorRays C h.1 j x u hir (hLeft u hp)

omit [T2Space M] in
/-- A point strictly within a material sphere side is incident to its
own triangle alone. Its inward halfplane agrees with the strict inward
radial halfplane of the material cut. -/
public theorem IndexedRegularBallCut.triangle_eq_of_mem_openSphereSide
    (a : C.Triangle × Fin 3) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (hSphere : C.materialFace a.1 (coordinateTriangleEdge a.2 s) ∈ S.position ⁻¹' Metric.sphere y r)
    (i : C.Triangle) {z : Plane} (hz : z ∈ Δ)
    (hi : C.materialFace i z = C.materialFace a.1 (coordinateTriangleEdge a.2 s)) :
    i = a.1 := by
  by_contra hne
  let x := C.materialFace a.1 (coordinateTriangleEdge a.2 s)
  obtain ⟨j,hx⟩ := S.cover x
  obtain ⟨K,hK,hRad⟩ := C.exists_sphere_inwardDirection j hx hSphere
  obtain ⟨L,hL,hSide⟩ := C.exists_open_materialSideHalfplane a.1 a.2 j hs hx
  have hNonneg (u : Plane) (hu : 0 < L u) : 0 ≤ K u := hRad a.1 u (hSide u hu)
  obtain ⟨U,hU,hUn,hR⟩ := C.exists_open_materialInteriorDirections i j hz (hi.symm ▸ hx)
  obtain ⟨u,hu,huK⟩ := exists_mem_nonzero_of_isOpen hK hU hUn
  have hir : C.IsInteriorRay i j x u := by
    change C.IsInteriorRay i j (C.materialFace a.1 (coordinateTriangleEdge a.2 s)) u
    rw [← hi]
    exact hR u hu
  have hp : 0 < K u := lt_of_le_of_ne (hRad i u hir) (Ne.symm huK)
  exact not_two_materialInteriorRays C hne j x u hir
    (hSide u ((same_sign_of_nonneg_on_positive_halfplane hL hK hNonneg u).mpr hp))

/-- The closed paths of the actual opposite sides and the boundary
classification read from one finite side table. -/
public structure IndexedRegularBallCut.ClosedSideIncidence (EI EB : Type*) where
  sides : C.Triangle × Fin 3 ≃ (EI × Fin 2) ⊕ EB
  paired : ∀ e : EI, ∃ rev : Bool, ∀ t : I,
    let a := sides.symm (.inl (e,0))
    let b := sides.symm (.inl (e,1))
    C.materialFace a.1 (closedCoordinateTriangleSide a.2 t).val =
      C.materialFace b.1 (closedCoordinateTriangleSide b.2 (shoreParameter rev t)).val
  boundary : ∀ e : EB, ∀ t : I,
    let a := sides.symm (.inr e)
    C.materialFace a.1 (closedCoordinateTriangleSide a.2 t).val ∈ S.position ⁻¹' Metric.sphere y r

private theorem shoreParameter_strict (rev : Bool) (s : I) (hs : s.val ∈ Ioo 0 1) :
    (shoreParameter rev s).val ∈ Ioo 0 1 := by
  cases rev
  · exact hs
  · change 1-s.val ∈ Ioo 0 1
    exact ⟨by linarith [hs.2],by linarith [hs.1]⟩

set_option maxHeartbeats 950000 in
omit [T2Space M] in
/-- The actual fiber of a strictly open triangle side consists of the
given parameter and, only for an interior label, its reflected or
unreflected mate in the paired triangle. -/
public theorem IndexedRegularBallCut.closedSide_fiber {EI EB : Type*}
    (B : C.ClosedSideIncidence EI EB) (a : C.Triangle × Fin 3) (s : I) (hs : s.val ∈ Ioo 0 1)
    (i : C.Triangle) {z : Plane} (hz : z ∈ Δ)
    (h : C.materialFace i z = C.materialFace a.1 (closedCoordinateTriangleSide a.2 s).val) :
    (i = a.1 ∧ z = (closedCoordinateTriangleSide a.2 s).val) ∨
      ∃ (e : EI) (b : C.Triangle × Fin 3) (u : I),
        ((B.sides a = .inl (e,0) ∧ B.sides b = .inl (e,1)) ∨
          (B.sides a = .inl (e,1) ∧ B.sides b = .inl (e,0))) ∧
        u.val ∈ Ioo 0 1 ∧ i = b.1 ∧ z = (closedCoordinateTriangleSide b.2 u).val := by
  by_cases hi : i = a.1
  · exact Or.inl ⟨hi,C.materialFace_injOn a.1 (x₁ := z) hz (closedCoordinateTriangleSide a.2 s).property
      (show C.materialFace a.1 z = _ by simpa only [hi] using h)⟩
  · match he : B.sides a with
    | .inr e =>
      have hSphere := B.boundary e s
      rw [he.symm,B.sides.symm_apply_apply] at hSphere
      exact (hi (C.triangle_eq_of_mem_openSphereSide a hs hSphere i hz h)).elim
    | .inl (e,rank) =>
      obtain ⟨rev,hRev⟩ := B.paired e
      let u := shoreParameter rev s
      have hu := shoreParameter_strict rev s hs
      let a₀ := B.sides.symm (.inl (e,0))
      let a₁ := B.sides.symm (.inl (e,1))
      have hpair (s : I) : C.materialFace a₀.1 (closedCoordinateTriangleSide a₀.2 s).val =
          C.materialFace a₁.1 (closedCoordinateTriangleSide a₁.2 (shoreParameter rev s)).val := hRev s
      have h₀ : B.sides a₀ = .inl (e,0) := B.sides.apply_symm_apply _
      have h₁ : B.sides a₁ = .inl (e,1) := B.sides.apply_symm_apply _
      have hne : a₀ ≠ a₁ := by
        intro heq
        have e' := h₀.symm.trans ((congrArg B.sides heq).trans h₁)
        simp at e'
      fin_cases rank
      · have ha : a₀ = a := B.sides.injective (h₀.trans he.symm)
        have hap : C.materialFace a.1 (closedCoordinateTriangleSide a.2 s).val =
            C.materialFace a₁.1 (closedCoordinateTriangleSide a₁.2 u).val := ha ▸ hpair s
        have hi' := (C.triangle_eq_of_mem_paired_openSides a a₁ (ha ▸ hne) hs hu hap i hz h).resolve_left hi
        have h' : C.materialFace a₁.1 z = C.materialFace a₁.1 (closedCoordinateTriangleSide a₁.2 u).val :=
          (congrArg (fun j ↦ C.materialFace j z) hi'.symm).trans (h.trans hap)
        exact Or.inr ⟨e,a₁,u,Or.inl ⟨rfl,h₁⟩,hu,hi',
          C.materialFace_injOn a₁.1 hz (closedCoordinateTriangleSide a₁.2 u).property h'⟩
      · have ha : a₁ = a := B.sides.injective (h₁.trans he.symm)
        have hap : C.materialFace a.1 (closedCoordinateTriangleSide a.2 s).val =
            C.materialFace a₀.1 (closedCoordinateTriangleSide a₀.2 u).val := by
          have hp := hpair u
          rw [show shoreParameter rev u = s from shoreParameter_involutive rev s,ha] at hp
          exact hp.symm
        have hi' := (C.triangle_eq_of_mem_paired_openSides a a₀ (ha ▸ hne.symm) hs hu hap i hz h).resolve_left hi
        have h' : C.materialFace a₀.1 z = C.materialFace a₀.1 (closedCoordinateTriangleSide a₀.2 u).val :=
          (congrArg (fun j ↦ C.materialFace j z) hi'.symm).trans (h.trans hap)
        exact Or.inr ⟨e,a₀,u,Or.inr ⟨rfl,h₀⟩,hu,hi',
          C.materialFace_injOn a₀.1 hz (closedCoordinateTriangleSide a₀.2 u).property h'⟩

omit [T2Space M] in
/-- A material corner cannot be a hanging vertex. Any closed triangle
that contains that point has it as one of its own reference corners. -/
public theorem IndexedRegularBallCut.corner_incident_of_closedSides {EI EB : Type*}
    (B : C.ClosedSideIncidence EI EB) (a : C.Triangle) (l : Fin 3)
    (i : C.Triangle) {z : Plane} (hz : z ∈ Δ)
    (he : C.materialFace i z = C.materialFace a (referenceTriangleCorner l)) :
    ∃ j, z = referenceTriangleCorner j := by
  have hcorner : referenceTriangleCorner l ∈ Δ := referenceTriangleCorner_mem l
  rcases standardTriangle_mem_corner_or_openSide_or_interior hz with h | ⟨j,t,ht,hzEq⟩ | hzInt
  · exact h
  · have hSame : C.materialFace a (referenceTriangleCorner l) =
        C.materialFace i (closedCoordinateTriangleSide j t).val := he.symm.trans
      (congrArg (C.materialFace i) hzEq)
    rcases C.closedSide_fiber B (i,j) t ht a hcorner hSame with h | ⟨_,b,s,_,hs,_,h⟩
    · exact (strictSide_ne_referenceCorner j l ht h.2.symm).elim
    · exact (strictSide_ne_referenceCorner b.2 l hs h.symm).elim
  · have hi : i = a := C.triangle_eq_of_mem_open_and_closed
      (x := C.materialFace i z) (mem_image_of_mem _ hzInt) ⟨_,hcorner,he.symm⟩
    subst i
    exact ⟨l,C.materialFace_injOn a hz hcorner he⟩

omit [T2Space M] in
/-- The actual positional vertex labels give all the corner incidences
required by the unoriented angle sum theorem. -/
public theorem IndexedRegularBallCut.vertex_incident_of_closedSides {EI EB : Type*}
    (B : C.ClosedSideIncidence EI EB) (v : C.InteriorVertex ⊕ C.BoundaryVertex)
    (i : C.Triangle) (h : C.vertexPoint v ∈ C.materialFace i '' Δ) :
    ∃ j, C.materialFace i (referenceTriangleCorner j) = C.vertexPoint v := by
  have hV : C.vertexPoint v ∈ range C.cornerPoint := by
    rcases v with v | v
    · exact v.property.1
    · exact v.property.1
  obtain ⟨⟨a,l⟩,hAl⟩ := hV
  obtain ⟨z,hz,he⟩ := h
  have ha : C.materialFace a (referenceTriangleCorner (l+1)) = C.vertexPoint v := hAl
  obtain ⟨j,rfl⟩ := C.corner_incident_of_closedSides B a (l+1) i hz (he.trans ha.symm)
  exact ⟨j,he⟩

omit [T2Space M] in
/-- Equality between any two closed material parameters is completely
classified: it is within a face, between matched sides, or at a pair
of actual corners. -/
public theorem IndexedRegularBallCut.materialEquality_classify_closedStrata {EI EB : Type*}
    (B : C.ClosedSideIncidence EI EB) (a b : C.Triangle) (z w : Δ)
    (h : C.materialFace a z.val = C.materialFace b w.val) :
    (a = b ∧ z = w) ∨
      (∃ (e : EI) (i j : Fin 3) (s t : I),
        ((B.sides (a,i) = .inl (e,0) ∧ B.sides (b,j) = .inl (e,1)) ∨
          (B.sides (a,i) = .inl (e,1) ∧ B.sides (b,j) = .inl (e,0))) ∧
        s.val ∈ Ioo 0 1 ∧ t.val ∈ Ioo 0 1 ∧
        z = closedCoordinateTriangleSide i s ∧ w = closedCoordinateTriangleSide j t) ∨
      (∃ i j : Fin 3, z.val = referenceTriangleCorner i ∧ w.val = referenceTriangleCorner j) := by
  rcases standardTriangle_mem_corner_or_openSide_or_interior z.property with ⟨i,hi⟩ | ⟨i,s,hs,hi⟩ | hInt
  · have hp : C.materialFace b w.val = C.materialFace a (referenceTriangleCorner i) :=
      h.symm.trans (congrArg (C.materialFace a) hi)
    obtain ⟨j,hj⟩ := C.corner_incident_of_closedSides B a i b w.property hp
    exact Or.inr (Or.inr ⟨i,j,hi,hj⟩)
  · have hp : C.materialFace b w.val = C.materialFace a (closedCoordinateTriangleSide i s).val :=
      h.symm.trans (congrArg (C.materialFace a) hi)
    obtain hb | ⟨e,c,t,hc,ht,hb,hw⟩ := C.closedSide_fiber B (a,i) s hs b w.property hp
    · exact Or.inl ⟨hb.1.symm,Subtype.ext (hi.trans hb.2.symm)⟩
    · have hc' :
          (B.sides (a,i) = .inl (e,0) ∧ B.sides (b,c.2) = .inl (e,1)) ∨
          (B.sides (a,i) = .inl (e,1) ∧ B.sides (b,c.2) = .inl (e,0)) := by
        rw [hb,Prod.mk.eta]
        exact hc
      exact Or.inr (Or.inl ⟨e,i,c.2,s,t,hc',hs,ht,Subtype.ext hi,Subtype.ext hw⟩)
  · have hab : a = b :=
      C.triangle_eq_of_mem_open_and_closed (mem_image_of_mem _ hInt) ⟨w.val,w.property,h.symm⟩
    subst b
    exact Or.inl ⟨rfl,Subtype.ext (C.materialFace_injOn a z.property w.property h)⟩

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
