module

public import LeanGeometry.Ilmanen1995.BoundaryTurning
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.LinearCombination

/-! # Finite gluing for the Gauss–Bonnet identity

Oriented side integrals cancel in pairs, the corner sums regroup at their
vertices, and a.e. disjoint face regions add their curvature integrals. The
per-face turning identity, the local angle sums, the incidence data, and the
existence of a triangulation of a given surface are geometric inputs.
-/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Set Function
open scoped BigOperators

/-- Reversing the unit interval changes the sign of the signed edge density
integral. The argument reversal moves the same density along the same edge. -/
public theorem intervalIntegral_reverse_signed_edge (f : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..1, -f (1 - t)) = -(∫ t in (0 : ℝ)..1, f t) := by
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left]
  simp

/-- Reversal preserves the ambient curvature vector and speed. If the
conormal points into the face on the other side, its sign changes, as does
the signed geodesic curvature density. -/
public theorem geodesicCurvature_mul_speed_reverse_conormal {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (γ n : ℝ → E) (t : ℝ) :
    geodesicCurvature (fun u ↦ γ (1 - u)) (fun u ↦ -n (1 - u)) t *
        ‖deriv (fun u ↦ γ (1 - u)) t‖ =
      -(geodesicCurvature γ n (1 - t) * ‖deriv γ (1 - t)‖) := by
  let T := fun u ↦ NormedSpace.normalize (deriv γ u)
  have hT : (fun u ↦ NormedSpace.normalize (deriv (fun v ↦ γ (1 - v)) u)) =
      fun u ↦ -T (1 - u) := by
    funext u
    rw [deriv_comp_const_sub, NormedSpace.normalize_neg]
  have hderivT : deriv (fun u ↦ -T (1 - u)) t = deriv T (1 - t) := by
    change deriv (-(fun u : ℝ ↦ T (1 - u))) t = _
    rw [deriv.neg, deriv_comp_const_sub, neg_neg]
  unfold geodesicCurvature curveCurvatureVector
  rw [hT, hderivT, deriv_comp_const_sub, norm_neg]
  simp only [T, inner_neg_right, neg_mul]

/-- Integrating the signed geodesic curvature density with the neighboring
conormal across a shared side gives the negative of the original integral. -/
public theorem intervalIntegral_geodesicCurvature_mul_speed_reverse_conormal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (γ n : ℝ → E) :
    (∫ t in (0 : ℝ)..1, geodesicCurvature (fun u ↦ γ (1 - u)) (fun u ↦ -n (1 - u)) t *
        ‖deriv (fun u ↦ γ (1 - u)) t‖) =
      -(∫ t in (0 : ℝ)..1, geodesicCurvature γ n t * ‖deriv γ t‖) := by
  rw [← intervalIntegral_reverse_signed_edge (fun t ↦ geodesicCurvature γ n t * ‖deriv γ t‖)]
  exact intervalIntegral.integral_congr fun t _ ↦ geodesicCurvature_mul_speed_reverse_conormal γ n t

section Edges

variable {T EI EB : Type*} [Fintype T] [Fintype EI] [Fintype EB]

/-- Signed triangle-side integral. The two occurrences of an interior edge
have opposite orientations, while a boundary edge has one occurrence in the
induced boundary orientation. -/
@[expose] public noncomputable def orientedSideIntegral
    (inside : EI → ℝ → ℝ) (boundary : EB → ℝ → ℝ) : (EI × Fin 2) ⊕ EB → ℝ
  | Sum.inl (e, j) =>
      if j = 0 then ∫ t in (0 : ℝ)..1, inside e t else ∫ t in (0 : ℝ)..1, -inside e (1 - t)
  | Sum.inr e => ∫ t in (0 : ℝ)..1, boundary e t

/-- One occurrence for a boundary side and two for an interior side give
the edge-count relation without a separate numerical incidence premise. -/
public theorem triangle_sides_card_eq (sides : T × Fin 3 ≃ (EI × Fin 2) ⊕ EB) :
    3 * Fintype.card T = 2 * Fintype.card EI + Fintype.card EB := by
  simpa only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Nat.mul_comm] using
    Fintype.card_congr sides

/-- The interior edges disappear when all oriented triangle sides are summed. -/
public theorem sum_oriented_triangle_sides_eq_boundary
    (sides : T × Fin 3 ≃ (EI × Fin 2) ⊕ EB)
    (inside : EI → ℝ → ℝ) (boundary : EB → ℝ → ℝ) :
    (∑ t : T, ∑ j : Fin 3, orientedSideIntegral inside boundary (sides (t, j))) =
      ∑ e : EB, ∫ u in (0 : ℝ)..1, boundary e u := by
  have hin (e : EI) :
      (∑ j : Fin 2, orientedSideIntegral inside boundary (Sum.inl (e, j))) = 0 := by
    rw [Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [orientedSideIntegral, ite_true, ite_eq_right h10,
      intervalIntegral_reverse_signed_edge, add_neg_cancel]
  calc
    _ = ∑ p : T × Fin 3, orientedSideIntegral inside boundary (sides p) :=
      (Fintype.sum_prod_type _).symm
    _ = ∑ p : (EI × Fin 2) ⊕ EB, orientedSideIntegral inside boundary p :=
      sides.sum_comp _
    _ = _ := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [hin, Finset.sum_const_zero, zero_add]
      rfl

end Edges

/-- A boundary vertex has one outgoing positively oriented boundary edge.
This gives the boundary edge count directly from finite incidence. -/
public theorem boundary_edges_card_eq_vertices {EB VB : Type*} [Fintype EB] [Fintype VB]
    (tail : EB → VB) (hTail : ∀ v : VB, ∃! e, tail e = v) :
    Fintype.card EB = Fintype.card VB := by
  have hbij : Bijective tail := by
    refine ⟨?_, fun v ↦ (hTail v).exists⟩
    intro e e' he
    obtain ⟨_, _, huniq⟩ := hTail (tail e)
    exact (huniq e rfl).trans (huniq e' he.symm).symm
  exact Fintype.card_congr (Equiv.ofBijective tail hbij)

section Corners

variable {T VI VB : Type*} [Fintype T] [Fintype VI] [Fintype VB]

/-- Sum of corner angles over the fiber of the indicated vertex. -/
@[expose] public noncomputable def vertexAngleSum (vertex : T × Fin 3 → VI ⊕ VB)
    (angle : T × Fin 3 → ℝ) (v : VI ⊕ VB) : ℝ := by
  classical
  exact ∑ p : {p // vertex p = v}, angle p

/-- Reindex all corners by their vertices and sum the separate interior and
smooth boundary angle identities. -/
public theorem sum_triangle_angles_eq_of_vertex_angle_sums
    (vertex : T × Fin 3 → VI ⊕ VB) (angle : T × Fin 3 → ℝ)
    (hInterior : ∀ v : VI, vertexAngleSum vertex angle (Sum.inl v) = 2 * Real.pi)
    (hBoundary : ∀ v : VB, vertexAngleSum vertex angle (Sum.inr v) = Real.pi) :
    (∑ t : T, ∑ j : Fin 3, angle (t, j)) =
      (Fintype.card VI : ℝ) * (2 * Real.pi) + (Fintype.card VB : ℝ) * Real.pi := by
  classical
  calc
    _ = ∑ p : T × Fin 3, angle p := (Fintype.sum_prod_type _).symm
    _ = ∑ p : Σ v : VI ⊕ VB, {p // vertex p = v}, angle p.2 :=
      ((Equiv.sigmaFiberEquiv vertex).sum_comp angle).symm
    _ = ∑ v : VI ⊕ VB, vertexAngleSum vertex angle v := Fintype.sum_sigma _
    _ = _ := by
      rw [Fintype.sum_sum_type]
      simp only [hInterior, hBoundary, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Corners

/-- Finite Gauss–Bonnet assembly. The face regions may meet along edges and
vertices as long as these overlaps are null for the area measure. The two
angle premises describe a full tangent circle at an interior vertex and a
half-circle at a smooth boundary vertex. -/
public theorem integral_gauss_add_boundary_eq_euler_of_triangulation_data
    {P T EI EB VI VB : Type*} [MeasurableSpace P]
    [Fintype T] [Fintype EI] [Fintype EB] [Fintype VI] [Fintype VB]
    (μ : Measure P) (piece : T → Set P) (K : P → ℝ)
    (hPiece : ∀ t, NullMeasurableSet (piece t) μ)
    (hDisjoint : Pairwise (AEDisjoint μ on piece))
    (hK : IntegrableOn K (⋃ t, piece t) μ)
    (sides : T × Fin 3 ≃ (EI × Fin 2) ⊕ EB)
    (inside : EI → ℝ → ℝ) (boundary : EB → ℝ → ℝ)
    (tail : EB → VB) (hTail : ∀ v : VB, ∃! e, tail e = v)
    (vertex : T × Fin 3 → VI ⊕ VB) (angle : T × Fin 3 → ℝ)
    (hInterior : ∀ v : VI, vertexAngleSum vertex angle (Sum.inl v) = 2 * Real.pi)
    (hBoundary : ∀ v : VB, vertexAngleSum vertex angle (Sum.inr v) = Real.pi)
    (hTurning : ∀ t : T,
      (∫ x in piece t, K x ∂μ) +
        (∑ j : Fin 3, orientedSideIntegral inside boundary (sides (t, j))) +
        (∑ j : Fin 3, (Real.pi - angle (t, j))) = 2 * Real.pi) :
    (∫ x in ⋃ t, piece t, K x ∂μ) + (∑ e : EB, ∫ u in (0 : ℝ)..1, boundary e u) =
      2 * Real.pi * ((Fintype.card VI : ℝ) + Fintype.card VB -
        Fintype.card EI - Fintype.card EB + Fintype.card T) := by
  have hCurvature : (∫ x in ⋃ t, piece t, K x ∂μ) = ∑ t : T, ∫ x in piece t, K x ∂μ := by
    rw [integral_iUnion_ae hPiece hDisjoint hK, tsum_fintype]
  have hSum : (∑ t : T, ((∫ x in piece t, K x ∂μ) +
        (∑ j : Fin 3, orientedSideIntegral inside boundary (sides (t, j))) +
        (∑ j : Fin 3, (Real.pi - angle (t, j))))) = ∑ _t : T, 2 * Real.pi :=
    Finset.sum_congr rfl (fun t _ ↦ hTurning t)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hSum
  rw [← hCurvature, sum_oriented_triangle_sides_eq_boundary sides inside boundary,
    sum_triangle_angles_eq_of_vertex_angle_sums vertex angle hInterior hBoundary] at hSum
  have hSides : 3 * (Fintype.card T : ℝ) = 2 * Fintype.card EI + Fintype.card EB := by
    exact_mod_cast triangle_sides_card_eq sides
  have hEdgeBoundary : (Fintype.card EB : ℝ) = Fintype.card VB := by
    exact_mod_cast boundary_edges_card_eq_vertices tail hTail
  linear_combination hSum - Real.pi * hSides + Real.pi * hEdgeBoundary

end LeanGeometry.Ilmanen1995
