module

public import LeanGeometry.Ilmanen1995.TriangulatedBoundary
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Gauss–Bonnet seam cancellation without orienting the surface

Each face can traverse a shared edge in either direction. The signed
geodesic-curvature integral depends on its inward conormal. Reversal of
the parameter with the conormal pulled back preserves the integral.
-/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Set
open scoped BigOperators InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The signed geodesic-curvature density is unchanged by parameter
reversal when the conormal is pulled back without a sign change. -/
public theorem signedGeodesicEdgeDensity_reverse_same_conormal
    (γ n : ℝ → E) (t : ℝ) :
    signedGeodesicEdgeDensity (fun u ↦ γ (1 - u)) (fun u ↦ n (1 - u)) t =
      signedGeodesicEdgeDensity γ n (1 - t) := by
  simpa only [signedGeodesicEdgeDensity, Pi.neg_apply, neg_neg,
    geodesicCurvature, inner_neg_right, neg_mul] using
      geodesicCurvature_mul_speed_reverse_conormal γ (-n) t

/-- Reversing a path with the same inward conormal preserves the edge integral. -/
public theorem integral_signedGeodesicEdgeDensity_reverse_same_conormal
    (γ n : ℝ → E) :
    (∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (fun u ↦ γ (1 - u)) (fun u ↦ n (1 - u)) t) =
      ∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity γ n t := by
  calc
    _ = ∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity γ n (1 - t) :=
      intervalIntegral.integral_congr fun t _ ↦ signedGeodesicEdgeDensity_reverse_same_conormal γ n t
    _ = _ := by
      simpa only [sub_self, sub_zero] using
        intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
          (signedGeodesicEdgeDensity γ n) 1

/-- Opposite conormals along the same parametrized edge have opposite integrals. -/
public theorem integral_signedGeodesicEdgeDensity_opposite_conormal (γ n : ℝ → E) :
    (∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity γ (fun u ↦ -n u) t) =
      -(∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity γ n t) := by
  simp only [signedGeodesicEdgeDensity, geodesicCurvature, inner_neg_right, neg_mul,
    intervalIntegral.integral_neg]

private theorem integral_signedGeodesicEdgeDensity_comp_optional_reverse
    (γ n : ℝ → E) (rev : Bool) :
    (∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity
      (γ ∘ fun u ↦ if rev then 1 - u else u) (n ∘ fun u ↦ if rev then 1 - u else u) t) =
      ∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity γ n t := by
  cases rev
  · rfl
  · exact integral_signedGeodesicEdgeDensity_reverse_same_conormal γ n

variable {EI EB : Type*}

/-- The sign of an interior occurrence is determined by the inward
conormal. Its path traversal can be chosen independently, as can the
traversal of each exterior occurrence. -/
public theorem integral_signedGeodesicEdgeDensity_eq_orientedSideIntegral_of_traversal
    (inside insideNormal : EI → ℝ → E) (boundary boundaryNormal : EB → ℝ → E)
    (side : (EI × Fin 2) ⊕ EB) (rev : Bool) (γ n : ℝ → E) :
    let q (t : ℝ) := if rev then 1 - t else t
    EqOn γ (match side with
      | Sum.inl (e, _) => inside e ∘ q
      | Sum.inr e => boundary e ∘ q) (Icc 0 1) →
    EqOn n (match side with
      | Sum.inl (e, j) => if j = 0 then insideNormal e ∘ q else fun t ↦ -insideNormal e (q t)
      | Sum.inr e => boundaryNormal e ∘ q) (Icc 0 1) →
    (∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity γ n t) =
      orientedSideIntegral
        (fun e ↦ signedGeodesicEdgeDensity (inside e) (insideNormal e))
        (fun e ↦ signedGeodesicEdgeDensity (boundary e) (boundaryNormal e)) side := by
  intro q hγ hn
  cases side with
  | inl ej =>
    obtain ⟨e, j⟩ := ej
    by_cases hj : j = 0
    · have hN : EqOn n (insideNormal e ∘ q) (Icc 0 1) := by
        simpa only [ite_eq_left hj] using hn
      rw [integral_signedGeodesicEdgeDensity_congr hγ hN]
      simpa only [orientedSideIntegral, ite_eq_left hj, q] using
        integral_signedGeodesicEdgeDensity_comp_optional_reverse (inside e) (insideNormal e) rev
    · have hN : EqOn n ((fun t ↦ -insideNormal e t) ∘ q) (Icc 0 1) := by
        exact fun t ht ↦ by simpa only [ite_eq_right hj, Function.comp_apply] using hn ht
      rw [integral_signedGeodesicEdgeDensity_congr hγ hN]
      change (∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (inside e ∘ q)
        ((fun t ↦ -insideNormal e t) ∘ q) t) = _
      dsimp only [q]
      rw [integral_signedGeodesicEdgeDensity_comp_optional_reverse (inside e)
        (fun t ↦ -insideNormal e t) rev,
        integral_signedGeodesicEdgeDensity_opposite_conormal]
      simp only [orientedSideIntegral, ite_eq_right hj, intervalIntegral_reverse_signed_edge]
  | inr e =>
    rw [integral_signedGeodesicEdgeDensity_congr hγ hn]
    exact integral_signedGeodesicEdgeDensity_comp_optional_reverse (boundary e) (boundaryNormal e) rev

/-- Assemble the actual face edge integrals when conormals on a shared
interior edge are opposite and the face parametrizations may independently
reverse that edge. The vertex angles and local Gauss–Bonnet identity are
the same geometric inputs as in the finite assembly theorem. -/
public theorem integral_gauss_add_boundary_eq_euler_of_triangle_edges
    {P T VI VB : Type*} [MeasurableSpace P]
    [Fintype T] [Fintype EI] [Fintype EB] [Fintype VI] [Fintype VB]
    (μ : Measure P) (piece : T → Set P) (K : P → ℝ)
    (hPiece : ∀ t, NullMeasurableSet (piece t) μ)
    (hDisjoint : Pairwise (AEDisjoint μ on piece))
    (hK : IntegrableOn K (⋃ t, piece t) μ)
    (sides : T × Fin 3 ≃ (EI × Fin 2) ⊕ EB)
    (inside insideNormal : EI → ℝ → E) (boundary boundaryNormal : EB → ℝ → E)
    (γ n : T × Fin 3 → ℝ → E) (rev : T × Fin 3 → Bool)
    (tail : EB → VB) (hTail : ∀ v : VB, ∃! e, tail e = v)
    (vertex : T × Fin 3 → VI ⊕ VB) (angle : T × Fin 3 → ℝ)
    (hInterior : ∀ v : VI, vertexAngleSum vertex angle (Sum.inl v) = 2 * Real.pi)
    (hBoundary : ∀ v : VB, vertexAngleSum vertex angle (Sum.inr v) = Real.pi)
    (hTurning : ∀ t : T,
      (∫ x in piece t, K x ∂μ) +
        (∑ j : Fin 3, ∫ s in (0 : ℝ)..1, signedGeodesicEdgeDensity (γ (t,j)) (n (t,j)) s) +
        (∑ j : Fin 3, (Real.pi - angle (t,j))) = 2 * Real.pi) :
    let q (side : T × Fin 3) (t : ℝ) := if rev side then 1 - t else t
    (∀ a, EqOn (γ a) (match sides a with
      | Sum.inl (e, _) => inside e ∘ q a
      | Sum.inr e => boundary e ∘ q a) (Icc 0 1)) →
    (∀ a, EqOn (n a) (match sides a with
      | Sum.inl (e, j) => if j = 0 then insideNormal e ∘ q a else fun t ↦ -insideNormal e (q a t)
      | Sum.inr e => boundaryNormal e ∘ q a) (Icc 0 1)) →
    (∫ x in ⋃ t, piece t, K x ∂μ) +
      (∑ e : EB, ∫ s in (0 : ℝ)..1, signedGeodesicEdgeDensity (boundary e) (boundaryNormal e) s) =
      2 * Real.pi * ((Fintype.card VI : ℝ) + Fintype.card VB -
        Fintype.card EI - Fintype.card EB + Fintype.card T) := by
  intro q hγ hn
  refine integral_gauss_add_boundary_eq_euler_of_triangulation_data μ piece K hPiece hDisjoint hK sides
    (fun e ↦ signedGeodesicEdgeDensity (inside e) (insideNormal e))
    (fun e ↦ signedGeodesicEdgeDensity (boundary e) (boundaryNormal e))
    tail hTail vertex angle hInterior hBoundary fun t ↦ ?_
  have hSide (j : Fin 3) := integral_signedGeodesicEdgeDensity_eq_orientedSideIntegral_of_traversal
    inside insideNormal boundary boundaryNormal (sides (t,j)) (rev (t,j)) (γ (t,j)) (n (t,j))
    (hγ (t,j)) (hn (t,j))
  simpa only [hSide] using hTurning t

end LeanGeometry.Ilmanen1995
