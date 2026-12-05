module

public import LeanGeometry.Ilmanen1995.MultiChartVertexFans
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Local material vertex angles with independent face orientations -/

namespace LeanGeometry.Ilmanen1995

open Filter Function InnerProductGeometry Set
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle
local notation "R" => referenceTriangleCorner

private theorem cross_map_equiv (L : Plane ≃L[ℝ] Plane) (x y : Plane) :
    planarEdgeCross (L x) (L y) = L.toLinearEquiv.toLinearMap.det * planarEdgeCross x y := by
  rw [← basis_det_finTwoProd_eq_planarEdgeCross, ← basis_det_finTwoProd_eq_planarEdgeCross]
  have hPair : (![L x,L y] : Fin 2 → Plane) = L.toLinearEquiv.toLinearMap ∘ ![x,y] := by
    funext i
    fin_cases i <;> rfl
  rw [hPair, Module.Basis.det_comp]

private theorem cross_reverse (u v : Plane) : planarEdgeCross u v = -planarEdgeCross v u := by
  unfold planarEdgeCross
  ring

/-- In the common vertex coordinates, take the two actual tangent rays
in their positive order. For a negative face Jacobian exchange the rays.
The resulting closed and open sectors are the exact derivative images
of the original reference cone and sector. -/
public theorem derivativeTriangleCorner_sectors_eq_ordered_rays (i : Fin 3)
    (L : Plane ≃L[ℝ] Plane) :
    let a := L (R (finRotate 3 i) - R i)
    let b := L (R (finRotate 3 (finRotate 3 i)) - R i)
    let positive := 0 < L.toLinearEquiv.toLinearMap.det
    let u := if positive then a else b
    let v := if positive then b else a
    0 < planarEdgeCross u v ∧
      L.symm ⁻¹' referenceTriangleCornerCone i = planarClosedRaySector u v ∧
      L.symm ⁻¹' referenceTriangleCornerSector i = planarOpenRaySector u v := by
  dsimp only
  by_cases hL : 0 < L.toLinearEquiv.toLinearMap.det
  · simpa only [ite_eq_left hL] using derivativeTriangleCorner_sectors_eq_rays i L hL
  · simp only [ite_eq_right hL]
    let x := R (finRotate 3 i) - R i
    let y := R (finRotate 3 (finRotate 3 i)) - R i
    let d := L.toLinearEquiv.toLinearMap.det
    have hD : d < 0 := lt_of_le_of_ne (le_of_not_gt hL) (IsUnit.ne_zero L.toLinearEquiv.isUnit_det')
    have hId : 0 < (ContinuousLinearEquiv.refl ℝ Plane).toLinearEquiv.toLinearMap.det := by
      change 0 < LinearMap.det (LinearMap.id : Plane →ₗ[ℝ] Plane)
      simp
    obtain ⟨hCross,hCone,hSector⟩ :=
      derivativeTriangleCorner_sectors_eq_rays i (ContinuousLinearEquiv.refl ℝ Plane) hId
    change 0 < planarEdgeCross x y at hCross
    change referenceTriangleCornerCone i = planarClosedRaySector x y at hCone
    change referenceTriangleCornerSector i = planarOpenRaySector x y at hSector
    have hLeft (w : Plane) : planarEdgeCross (L y) w = (-d) * planarEdgeCross (L.symm w) y := by
      have h := cross_map_equiv L (L.symm w) y
      rw [ContinuousLinearEquiv.apply_symm_apply] at h
      rw [cross_reverse (L y) w, h, neg_mul]
    have hRight (w : Plane) : planarEdgeCross w (L x) = (-d) * planarEdgeCross x (L.symm w) := by
      have h := cross_map_equiv L x (L.symm w)
      rw [ContinuousLinearEquiv.apply_symm_apply] at h
      rw [cross_reverse w (L x), h, neg_mul]
    have hPos : 0 < -d := neg_pos.mpr hD
    refine ⟨?_, ?_, ?_⟩
    · change 0 < planarEdgeCross (L y) (L x)
      rw [hLeft, ContinuousLinearEquiv.symm_apply_apply]
      exact mul_pos hPos hCross
    · rw [hCone]
      ext w
      change (0 ≤ planarEdgeCross x (L.symm w) ∧ 0 ≤ planarEdgeCross (L.symm w) y) ↔
        (0 ≤ planarEdgeCross (L y) w ∧ 0 ≤ planarEdgeCross w (L x))
      rw [hLeft,hRight,mul_nonneg_iff_of_pos_left hPos,mul_nonneg_iff_of_pos_left hPos]
      exact and_comm
    · rw [hSector]
      ext w
      change (0 < planarEdgeCross x (L.symm w) ∧ 0 < planarEdgeCross (L.symm w) y) ↔
        (0 < planarEdgeCross (L y) w ∧ 0 < planarEdgeCross w (L x))
      rw [hLeft,hRight,mul_pos_iff_of_pos_left hPos,mul_pos_iff_of_pos_left hPos]
      exact and_comm

/-- The genuine tangent sectors sum to the plane or half-plane angle,
with no orientation requirement on the individual face derivatives. -/
public theorem sum_induced_corner_angles_of_unoriented_derivative_tiling
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (X : Plane → E) (x : Plane) (hImm : Injective (fderiv ℝ X x))
    (k : ι → Fin 3) (L : ι → Plane ≃L[ℝ] Plane) (ell : Plane →L[ℝ] ℝ)
    (hCover : (⋃ i, (L i).symm ⁻¹' referenceTriangleCornerCone (k i)) = {u | 0 ≤ ell u})
    (hDis : Pairwise (fun i j ↦ Disjoint ((L i).symm ⁻¹' referenceTriangleCornerSector (k i))
      ((L j).symm ⁻¹' referenceTriangleCornerSector (k j)))) :
    let a (i : ι) := L i (R (finRotate 3 (k i)) - R (k i))
    let b (i : ι) := L i (R (finRotate 3 (finRotate 3 (k i))) - R (k i))
    letI : Decidable (ell = 0) := Classical.propDecidable _
    (∑ i, angle (fderiv ℝ X x (a i)) (fderiv ℝ X x (b i))) =
      if ell = 0 then 2 * Real.pi else Real.pi := by
  classical
  intro a b
  let positive (i : ι) := 0 < (L i).toLinearEquiv.toLinearMap.det
  let u (i : ι) := if positive i then a i else b i
  let v (i : ι) := if positive i then b i else a i
  have hRay (i : ι) : 0 < planarEdgeCross (u i) (v i) ∧
      (L i).symm ⁻¹' referenceTriangleCornerCone (k i) = planarClosedRaySector (u i) (v i) ∧
      (L i).symm ⁻¹' referenceTriangleCornerSector (k i) = planarOpenRaySector (u i) (v i) :=
    derivativeTriangleCorner_sectors_eq_ordered_rays (k i) (L i)
  have hAngle (i : ι) : angle (fderiv ℝ X x (a i)) (fderiv ℝ X x (b i)) =
      angle (fderiv ℝ X x (u i)) (fderiv ℝ X x (v i)) := by
    by_cases h : positive i
    · simp only [u,v,ite_eq_left h]
    · simp only [u,v,ite_eq_right h,angle_comm]
  simp_rw [hAngle]
  refine sum_induced_angles_of_planarRaySector_tiling X x hImm u v ell
    (fun i ↦ (hRay i).1) ?_ ?_
  · exact (iUnion_congr fun i ↦ (hRay i).2.1.symm).trans hCover
  · intro i j hij
    rw [← (hRay i).2.2, ← (hRay j).2.2]
    exact hDis hij

private theorem corner_mem (i : Fin 3) : R i ∈ Δ := by
  fin_cases i <;> norm_num [referenceTriangleCorner,standardCoordinateTriangle]

private theorem corner_injective : Injective R := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [referenceTriangleCorner]

/-- The sum of actual induced material edge angles at a vertex is the
plane or half-plane angle of its local cover. The face derivatives are
read in one common vertex chart only at the incident corners, even if
their original face charts are different and independently oriented. -/
public theorem vertexAngleSum_of_unoriented_materialChart_local_cover
    {M E T VI VB : Type*} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype T]
    (X : M → E) (F : T → Plane → M) (vertex : T × Fin 3 → VI ⊕ VB) (v : VI ⊕ VB)
    (p : M) (e : OpenPartialHomeomorph M Plane) (hp : p ∈ e.source)
    (hC : ∀ i, ContinuousOn (F i) Δ) (hI : ∀ i, InjOn (F i) Δ)
    (hCorner : ∀ i, p ∈ F i '' Δ → ∃ k, F i (R k) = p)
    (hDisj : Pairwise (fun i j ↦ Disjoint (F i '' interior Δ) (F j '' interior Δ)))
    (hRegular : ∀ i k, F i (R k) = p →
      ContDiffAt ℝ 1 (e ∘ F i) (R k) ∧ Injective (fderiv ℝ (e ∘ F i) (R k)))

    (hContinuousAt : ∀ i k, F i (R k) = p → ContinuousAt (F i) (R k))
    (hLabels : ∀ i j, F i (R (j+1)) = p ↔ vertex (i,j) = v)
    (hX : ContDiffAt ℝ 1 (X ∘ e.symm) (e p)) (hImm : Injective (fderiv ℝ (X ∘ e.symm) (e p)))
    (ell : Plane →L[ℝ] ℝ)
    (hLocal :
      (∀ᶠ w in 𝓝 (e p), (e.symm w ∈ ⋃ i, F i '' Δ) ↔ 0 ≤ ell (w-e p)) ∨
      ∃ g : Plane → ℝ, HasFDerivAt g ell (e p) ∧ g (e p) = 0 ∧ ell ≠ 0 ∧
        ∀ᶠ w in 𝓝 (e p), (e.symm w ∈ ⋃ i, F i '' Δ) ↔ 0 ≤ g w) :
    let angles (c : T × Fin 3) := InnerProductGeometry.angle
      (-(deriv (X ∘ F c.1 ∘ coordinateTriangleEdge c.2) 1))
      (deriv (X ∘ F c.1 ∘ coordinateTriangleEdge (c.2+1)) 0)
    letI : Decidable (ell = 0) := Classical.propDecidable _
    vertexAngleSum vertex angles v = if ell = 0 then 2 * Real.pi else Real.pi := by
  classical
  intro angles
  obtain ⟨k,L,hL,hCover,hSectors⟩ := exists_materialChart_tangentFan_of_local_cover
    F p e hp hC hI hCorner hDisj hRegular ell hLocal
  let A := {i : T // p ∈ F i '' Δ}
  let B := {c : T × Fin 3 // vertex c = v}
  let f (a : A) : B := ⟨(a.val,k a-1),(hLabels _ _).mp
    (by rw [sub_add_cancel]; exact (hL a).1)⟩
  have hf : Bijective f := by
    refine ⟨fun a b h ↦ Subtype.ext (congrArg (fun b : B ↦ b.val.1) h),?_⟩
    rintro ⟨⟨i,j⟩,hi⟩
    have hj := (hLabels i j).mpr hi
    let a : A := ⟨i,R (j+1),corner_mem _,hj⟩
    have hk : k a = j+1 := corner_injective
      (hI i (corner_mem _) (corner_mem _) ((hL a).1.trans hj.symm))
    exact ⟨a,Subtype.ext (by change (i,k a-1) = (i,j); rw [hk,add_sub_cancel_right])⟩
  let idx := Equiv.ofBijective f hf
  let _ : Fintype A := Fintype.ofFinite A
  let Y := X ∘ e.symm
  let aRay (a : A) := L a (R (finRotate 3 (k a)) - R (k a))
  let bRay (a : A) := L a (R (finRotate 3 (finRotate 3 (k a))) - R (k a))
  have hRead (a : A) : angles (idx a).val =
      InnerProductGeometry.angle (fderiv ℝ Y (e p) (aRay a)) (fderiv ℝ Y (e p) (bRay a)) := by
    let j := k a - 1
    have hK : j + 1 = k a := sub_add_cancel _ _
    let Q := e ∘ F a.val
    have hCornerQ : Q (R (k a)) = e p := congrArg e (hL a).1
    have hLoc (i : Fin 3) (t : ℝ) (hAt : coordinateTriangleEdge i t = R (k a)) :
        deriv (X ∘ F a.val ∘ coordinateTriangleEdge i) t =
        deriv (Y ∘ Q ∘ coordinateTriangleEdge i) t := by
      have hFc : ContinuousAt (F a.val) (coordinateTriangleEdge i t) := by
        rw [hAt]
        exact hContinuousAt a.val (k a) (hL a).1
      have hN : e.source ∈ 𝓝 (F a.val (coordinateTriangleEdge i t)) := by
        rw [hAt,(hL a).1]
        exact e.open_source.mem_nhds hp
      have hW : ∀ᶠ u in 𝓝 t, F a.val (coordinateTriangleEdge i u) ∈ e.source :=
        (hFc.comp (contDiff_coordinateTriangleEdge i).continuous.continuousAt) hN
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [hW] with u hu
      change X (F a.val (coordinateTriangleEdge i u)) =
        X (e.symm (e (F a.val (coordinateTriangleEdge i u))))
      rw [e.left_inv hu]
    have hEnd : coordinateTriangleEdge j 1 = R (k a) :=
      (referenceTriangleCorner_eq_edge_rays j).1.trans (congrArg R hK)
    have hStart : coordinateTriangleEdge (j+1) 0 = R (k a) :=
      (coordinateTriangleEdge_next_start j).trans hEnd
    have hQ : DifferentiableAt ℝ Q (R (j+1)) := by
      rw [hK]
      exact (hRegular a.val (k a) (hL a).1).1.differentiableAt one_ne_zero
    have hY : DifferentiableAt ℝ Y (Q (R (j+1))) := by
      rw [hK,hCornerQ]
      exact hX.differentiableAt one_ne_zero
    change InnerProductGeometry.angle (-(deriv (X ∘ F a.val ∘ coordinateTriangleEdge j) 1))
      (deriv (X ∘ F a.val ∘ coordinateTriangleEdge (j+1)) 0) = _
    rw [hLoc j 1 hEnd,hLoc (j+1) 0 hStart]
    have h := immersedTriangleCorner_angle_eq_derivative_rays j hQ hY
    simpa only [hK,hCornerQ,Y,Q,aRay,bRay,← (hL a).2,ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe] using h
  unfold vertexAngleSum
  rw [← idx.sum_comp (fun b ↦ angles b.val)]
  simp_rw [hRead]
  exact sum_induced_corner_angles_of_unoriented_derivative_tiling Y (e p) hImm k L ell hCover hSectors

end LeanGeometry.Ilmanen1995
