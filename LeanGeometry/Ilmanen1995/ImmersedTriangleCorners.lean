module

public import LeanGeometry.Ilmanen1995.FaceGeodesicCurvature
public import LeanGeometry.Ilmanen1995.PlanarSectorTiling
import Mathlib.Tactic.FinCases

/-! # Actual edge rays and angles at immersed triangle corners -/

namespace LeanGeometry.Ilmanen1995

open Function InnerProductGeometry Set
open scoped InnerProductSpace

local notation "Plane" => ℝ × ℝ

/-- At the end of reference side `i`, the outgoing velocity and the
negative incoming velocity are exactly the positively ordered corner rays. -/
public theorem referenceTriangleCorner_eq_edge_rays (i : Fin 3) :
    let k := i + 1
    let R := referenceTriangleCorner
    coordinateTriangleEdge i 1 = R k ∧
      coordinateTriangleEdgeVelocity k = R (finRotate 3 k) - R k ∧
      -coordinateTriangleEdgeVelocity i = R (finRotate 3 (finRotate 3 k)) - R k ∧
      planarEdgeCross (coordinateTriangleEdgeVelocity k) (-coordinateTriangleEdgeVelocity i) = 1 := by
  have h₀ : finRotate 3 (0 : Fin 3) = 1 := rfl
  have h₁ : finRotate 3 (1 : Fin 3) = 2 := rfl
  have h₂ : finRotate 3 (2 : Fin 3) = 0 := rfl
  fin_cases i <;> norm_num [referenceTriangleCorner, coordinateTriangleEdge,
    coordinateTriangleEdgeVelocity, planarEdgeCross, h₀, h₁, h₂]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The two actual edge derivatives, with the incoming one reversed, are
the images of the ordered reference corner rays under the same composed
differential of the face immersion. -/
public theorem immersedTriangleCorner_boundary_deriv_eq_rays
    {X : Plane → E} {Q : Plane → Plane} (i : Fin 3)
    (hQ : DifferentiableAt ℝ Q (referenceTriangleCorner (i + 1)))
    (hX : DifferentiableAt ℝ X (Q (referenceTriangleCorner (i + 1)))) :
    let k := i + 1
    let R := referenceTriangleCorner
    let D := (fderiv ℝ X (Q (R k))).comp (fderiv ℝ Q (R k))
    deriv (X ∘ Q ∘ coordinateTriangleEdge k) 0 = D (R (finRotate 3 k) - R k) ∧
      -deriv (X ∘ Q ∘ coordinateTriangleEdge i) 1 =
        D (R (finRotate 3 (finRotate 3 k)) - R k) := by
  obtain ⟨hEnd,hNext,hPrev,_⟩ := referenceTriangleCorner_eq_edge_rays i
  have hStart : coordinateTriangleEdge (i + 1) 0 = referenceTriangleCorner (i + 1) :=
    (coordinateTriangleEdge_next_start i).trans hEnd
  dsimp only
  constructor
  · have h := deriv_composed_coordinateTriangleEdge (i + 1)
      (hStart.symm ▸ hQ) (hStart.symm ▸ hX)
    rw [hStart,hNext] at h
    exact h
  · have h := deriv_composed_coordinateTriangleEdge i (hEnd.symm ▸ hQ) (hEnd.symm ▸ hX)
    rw [h, hEnd, ← hPrev]
    simp only [map_neg, ContinuousLinearMap.comp_apply]

/-- The actual interior angle occurring in the curved face Gauss–Bonnet
formula is the angle of the positively ordered differential rays. -/
public theorem immersedTriangleCorner_angle_eq_derivative_rays
    {X : Plane → E} {Q : Plane → Plane} (i : Fin 3)
    (hQ : DifferentiableAt ℝ Q (referenceTriangleCorner (i + 1)))
    (hX : DifferentiableAt ℝ X (Q (referenceTriangleCorner (i + 1)))) :
    let k := i + 1
    let R := referenceTriangleCorner
    let D := (fderiv ℝ X (Q (R k))).comp (fderiv ℝ Q (R k))
    angle (-deriv (X ∘ Q ∘ coordinateTriangleEdge i) 1)
        (deriv (X ∘ Q ∘ coordinateTriangleEdge k) 0) =
      angle (D (R (finRotate 3 k) - R k)) (D (R (finRotate 3 (finRotate 3 k)) - R k)) := by
  obtain ⟨hA,hB⟩ := immersedTriangleCorner_boundary_deriv_eq_rays i hQ hX
  dsimp only
  rw [hA,hB,angle_comm]

/-- In the common oriented material plane, the actual boundary speeds
bound the image of the exact reference tangent cone and its strict sector. -/
public theorem triangleCorner_boundary_deriv_sectors
    {Q : Plane → Plane} (i : Fin 3) (L : Plane ≃L[ℝ] Plane)
    (hQ : HasFDerivAt Q (L : Plane →L[ℝ] Plane) (referenceTriangleCorner (i + 1)))
    (hPos : 0 < L.toLinearEquiv.toLinearMap.det) :
    let a := deriv (Q ∘ coordinateTriangleEdge (i + 1)) 0
    let b := -deriv (Q ∘ coordinateTriangleEdge i) 1
    0 < planarEdgeCross a b ∧
      L.symm ⁻¹' referenceTriangleCornerCone (i + 1) = planarClosedRaySector a b ∧
      L.symm ⁻¹' referenceTriangleCornerSector (i + 1) = planarOpenRaySector a b := by
  obtain ⟨hEnd,hNext,hPrev,_⟩ := referenceTriangleCorner_eq_edge_rays i
  have hStart : coordinateTriangleEdge (i + 1) 0 = referenceTriangleCorner (i + 1) :=
    (coordinateTriangleEdge_next_start i).trans hEnd
  have hDer₁ : HasDerivAt (Q ∘ coordinateTriangleEdge (i + 1))
      (L (coordinateTriangleEdgeVelocity (i + 1))) 0 :=
    (hStart.symm ▸ hQ).comp_hasDerivAt 0 (hasDerivAt_coordinateTriangleEdge (i + 1) 0)
  have hDer₂ : HasDerivAt (Q ∘ coordinateTriangleEdge i) (L (coordinateTriangleEdgeVelocity i)) 1 :=
    (hEnd.symm ▸ hQ).comp_hasDerivAt 1 (hasDerivAt_coordinateTriangleEdge i 1)
  dsimp only
  rw [hDer₁.deriv, hDer₂.deriv, ← map_neg, hNext, hPrev]
  exact derivativeTriangleCorner_sectors_eq_rays (i + 1) L hPos

/-- A positive face chart sends the positively ordered reference corner
rays to a positive pair in its actual induced orthonormal frame. -/
public theorem immersedTriangleCorner_boundary_deriv_leftTurn_pos
    {X : Plane → E} {Q : Plane → Plane} (i : Fin 3)
    (hQ : DifferentiableAt ℝ Q (referenceTriangleCorner (i + 1)))
    (hX : DifferentiableAt ℝ X (Q (referenceTriangleCorner (i + 1))))
    (b : Module.Basis (Fin 2) ℝ Plane)
    (hFrame : Orthonormal ℝ
      (fun j ↦ fderiv ℝ X (Q (referenceTriangleCorner (i + 1))) (b j)))
    (hPos : 0 < b.det ((fderiv ℝ Q (referenceTriangleCorner (i + 1))).toLinearMap ∘
      (Module.Basis.finTwoProd ℝ))) :
    let L := fderiv ℝ X (Q (referenceTriangleCorner (i + 1)))
    let a := deriv (X ∘ Q ∘ coordinateTriangleEdge (i + 1)) 0
    let c := -deriv (X ∘ Q ∘ coordinateTriangleEdge i) 1
    0 < ⟪frameLeftTurn (L (b 0)) (L (b 1)) a, c⟫_ℝ := by
  intro L a c
  let P := (fderiv ℝ Q (referenceTriangleCorner (i + 1))).toLinearMap
  let u := coordinateTriangleEdgeVelocity (i + 1)
  let v := -coordinateTriangleEdgeVelocity i
  obtain ⟨_,hNext,hPrev,hCross⟩ := referenceTriangleCorner_eq_edge_rays i
  obtain ⟨hA,hC⟩ := immersedTriangleCorner_boundary_deriv_eq_rays i hQ hX
  rw [← hNext] at hA
  rw [← hPrev] at hC
  change 0 < ⟪frameLeftTurn (L (b 0)) (L (b 1))
    (deriv (X ∘ Q ∘ coordinateTriangleEdge (i + 1)) 0),
      -deriv (X ∘ Q ∘ coordinateTriangleEdge i) 1⟫_ℝ
  rw [hA,hC]
  let D := L.toLinearMap
  change 0 < ⟪frameLeftTurn (D (b 0)) (D (b 1)) (D (P u)), D (P v)⟫_ℝ
  rw [inner_frameLeftTurn_map_eq_basis_det b D hFrame]
  have hPair : (![P u, P v] : Fin 2 → Plane) = P ∘ ![u,v] := by
    funext j
    fin_cases j <;> rfl
  have hRef : (Module.Basis.finTwoProd ℝ).det ![u,v] = 1 :=
    (basis_det_finTwoProd_eq_planarEdgeCross u v).trans hCross
  have hBasis : b.det ![u,v] = b.det (Module.Basis.finTwoProd ℝ) := by
    have h := DFunLike.congr_fun (b.det.eq_smul_basis_det (Module.Basis.finTwoProd ℝ)) ![u,v]
    simpa only [smul_apply, smul_eq_mul, hRef, mul_one] using h
  rw [hPair, b.det_comp, hBasis, ← b.det_comp]
  exact hPos

end LeanGeometry.Ilmanen1995
