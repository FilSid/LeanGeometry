module

public import LeanGeometry.Ilmanen1995.PlanarVertexNeighborhoods
public import LeanGeometry.Ilmanen1995.ImmersedTriangleCorners
public import LeanGeometry.Ilmanen1995.InducedSectorAngles
import Mathlib.Tactic.FinCases

/-! # Angle sums at the true vertices of a planar immersion mesh -/

namespace LeanGeometry.Ilmanen1995

open Classical Filter Function InnerProductGeometry Set
open scoped BigOperators ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle
local notation "std" => Module.Basis.finTwoProd ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {E T VI VB : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype T]

private theorem material_corner_mem (k : Fin 3) : referenceTriangleCorner k ∈ Δ := by
  fin_cases k <;> norm_num [referenceTriangleCorner,standardCoordinateTriangle]

private theorem materialDerivative_positive_of_basis_det (D : Plane →L[ℝ] Plane)
    (hD : 0 < (std).det (fun j ↦ D (frame j))) : 0 < D.toLinearMap.det := by
  have hStd : (⇑(std) : Fin 2 → Plane) = frame := by
    funext j
    fin_cases j <;> simp
  have h : (fun j ↦ D (frame j)) = D.toLinearMap ∘ (std) := by
    rw [← hStd]
    rfl
  rwa [h,Module.Basis.det_comp,Module.Basis.det_self,mul_one] at hD

private theorem vertexAngleSum_of_incident_tangent_cones
    (X : Plane → E) (hX : ContDiff ℝ 1 X) (hImm : ∀ x, Injective (fderiv ℝ X x))
    {param : T → Plane → Plane} (hParam : ∀ i, ContDiff ℝ 1 (param i))
    (hInj : ∀ i, InjOn (param i) Δ)
    (hPos : ∀ i, ∀ z ∈ Δ, 0 < (std).det (fun j ↦ fderiv ℝ (param i) z (frame j)))
    {vertex : T × Fin 3 → VI ⊕ VB} (d : PlanarVertexNeighborhoods param vertex) (v : VI ⊕ VB)
    (ell : Plane →L[ℝ] ℝ) :
    let A := {i // d.position v ∈ param i '' Δ}
    ∀ (k : A → Fin 3) (L : A → Plane ≃L[ℝ] Plane),
      (∀ i : A, param i.val (referenceTriangleCorner (k i)) = d.position v ∧
        (L i : Plane →L[ℝ] Plane) = fderiv ℝ (param i.val) (referenceTriangleCorner (k i))) →
      (⋃ i : A, (L i).symm ⁻¹' referenceTriangleCornerCone (k i)) = {u | 0 ≤ ell u} →
      Pairwise (fun i j : A ↦ Disjoint ((L i).symm ⁻¹' referenceTriangleCornerSector (k i))
        ((L j).symm ⁻¹' referenceTriangleCornerSector (k j))) →
      let edge (c : T × Fin 3) := param c.1 ∘ coordinateTriangleEdge c.2
      let angles (c : T × Fin 3) := angle (-(deriv (X ∘ edge c) 1))
        (deriv (X ∘ edge (c.1,c.2+1)) 0)
      vertexAngleSum vertex angles v = if ell = 0 then 2 * Real.pi else Real.pi := by
  intro A k L hL hCover hDisjoint edge angles
  let R := referenceTriangleCorner
  let a (i : A) := L i (R (finRotate 3 (k i)) - R (k i))
  let b (i : A) := L i (R (finRotate 3 (finRotate 3 (k i))) - R (k i))
  have hD (i : A) : 0 < (L i).toLinearEquiv.toLinearMap.det := by
    change 0 < ((L i : Plane →L[ℝ] Plane).toLinearMap).det
    rw [(hL i).2]
    exact materialDerivative_positive_of_basis_det _ (hPos i.val _ (material_corner_mem _))
  let corners := d.incidentFaceEquiv hInj v k (fun i ↦ (hL i).1)
  have hAngle (i : A) : angles (corners i).val =
      angle (fderiv ℝ X (d.position v) (a i)) (fderiv ℝ X (d.position v) (b i)) := by
    let c := (corners i).val
    obtain ⟨hc,hk⟩ := d.incidentFaceEquiv_corner hInj v k (fun i ↦ (hL i).1) i
    have hc' : c.1 = i.val := hc
    have hk' : c.2 + 1 = k i := hk
    have hAngle' := immersedTriangleCorner_angle_eq_derivative_rays
      (X := X) (Q := param c.1) c.2 ((hParam c.1).differentiable_one _)
      (hX.differentiable_one _)
    change angles c = _
    simpa only [angles,edge,hc',hk',(hL i).1,← (hL i).2,ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe,a,b,R] using hAngle'
  unfold vertexAngleSum
  rw [← corners.sum_comp (fun c ↦ angles c.val)]
  simp_rw [hAngle]
  exact sum_induced_corner_angles_of_derivative_tiling X (d.position v) (hImm _)
    k L ell hD hCover hDisjoint

/-- Positive physical face charts with genuine interior and smooth
boundary vertex neighborhoods give the full induced angle sums.
The proof uses the actual transported tangent cones, and the finite
corner enumeration is forced by physical incidence. -/
public theorem vertexAngleSums_of_planarVertexNeighborhoods
    (X : Plane → E) (hX : ContDiff ℝ 1 X) (hImm : ∀ x, Injective (fderiv ℝ X x))
    {param : T → Plane → Plane} (hParam : ∀ i, ContDiff ℝ 1 (param i))
    (hInj : ∀ i, InjOn (param i) Δ)
    (hPos : ∀ i, ∀ z ∈ Δ, 0 < (std).det (fun j ↦ fderiv ℝ (param i) z (frame j)))
    (hDisjoint : Pairwise (Disjoint on fun i ↦ param i '' interior Δ))
    {vertex : T × Fin 3 → VI ⊕ VB} (d : PlanarVertexNeighborhoods param vertex) :
    let edge (c : T × Fin 3) := param c.1 ∘ coordinateTriangleEdge c.2
    let angles (c : T × Fin 3) := angle (-(deriv (X ∘ edge c) 1)) (deriv (X ∘ edge (c.1,c.2+1)) 0)
    (∀ v : VI, vertexAngleSum vertex angles (Sum.inl v) = 2 * Real.pi) ∧
    (∀ v : VB, vertexAngleSum vertex angles (Sum.inr v) = Real.pi) := by
  intro edge angles
  have hReg (i : T) (j : Fin 3) : ContDiffAt ℝ 1 (param i) (referenceTriangleCorner j) ∧
      Injective (fderiv ℝ (param i) (referenceTriangleCorner j)) := by
    refine ⟨(hParam i).contDiffAt,?_⟩
    have hD := (materialDerivative_positive_of_basis_det _
      (hPos i _ (material_corner_mem j))).ne'
    rw [Ne,LinearMap.det_eq_zero_iff_ker_ne_bot,not_not] at hD
    exact LinearMap.ker_eq_bot.mp hD
  constructor
  · intro v
    obtain ⟨k,L,hF,hC,hS⟩ := exists_tangentFan_of_finite_triangle_cover
      param (d.position (.inl v)) 0 (fun i ↦ (hParam i).continuous.continuousOn) hInj
      (d.incident_corner (.inl v)) (fun i j _ ↦ hReg i j) hDisjoint (by
        filter_upwards [d.interior_nhds v] with w hw
        simp [hw])
    simpa only [ite_eq_left rfl,ite_true] using
      vertexAngleSum_of_incident_tangent_cones X hX hImm hParam hInj hPos d (.inl v) 0 k L hF hC hS
  · intro v
    obtain ⟨g,ell,hg,hZero,hNZ,hNear⟩ := d.boundary_nhds v
    obtain ⟨k,L,hF,hC,hS⟩ := exists_tangentFan_of_smooth_boundary_cover
      param (d.position (.inr v)) g ell hg hZero hNZ
      (fun i ↦ (hParam i).continuous.continuousOn) hInj
      (d.incident_corner (.inr v)) (fun i j _ ↦ hReg i j) hDisjoint hNear
    simpa only [ite_eq_right hNZ] using
      vertexAngleSum_of_incident_tangent_cones X hX hImm hParam hInj hPos d (.inr v) ell k L hF hC hS

end LeanGeometry.Ilmanen1995
