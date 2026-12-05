module

public import LeanGeometry.Ilmanen1995.GaussBonnetAssembly
public import LeanGeometry.Ilmanen1995.TriangulatedAngles
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! # Geometric side and vertex data in Gauss–Bonnet gluing

Only the part of a shared edge between its endpoints matters for its
integral. Vertex angle data below use ordered tangent rays and the ordinary
angles between them, with a circular link at an interior vertex and a
linear link at a boundary vertex.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function InnerProductGeometry MeasureTheory Set
open scoped BigOperators Topology

/-- The coefficient of the geodesic-curvature integral in the given
parameter. Here the unit conormal points into the indicated face. -/
@[expose] public noncomputable def signedGeodesicEdgeDensity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (γ n : ℝ → E) (t : ℝ) : ℝ :=
  geodesicCurvature γ n t * ‖deriv γ t‖

/-- Different global extensions of a parametrized edge and its conormal
have the same geodesic-curvature integral on the edge. -/
public theorem integral_signedGeodesicEdgeDensity_congr
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ₁ γ₂ n₁ n₂ : ℝ → E} (hγ : EqOn γ₁ γ₂ (Icc 0 1)) (hn : EqOn n₁ n₂ (Icc 0 1)) :
    (∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity γ₁ n₁ t) =
      ∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity γ₂ n₂ t := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hs (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : γ₁ =ᶠ[𝓝 u] γ₂ :=
    Filter.mem_of_superset (Ioo_mem_nhds hu.1 hu.2) (fun _ hv ↦ hγ (Ioo_subset_Icc_self hv))
  have hT : (fun u ↦ NormedSpace.normalize (deriv γ₁ u)) =ᶠ[𝓝 t]
      fun u ↦ NormedSpace.normalize (deriv γ₂ u) :=
    Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) (fun u hu ↦ congrArg NormedSpace.normalize (hs u hu).deriv_eq)
  simp only [signedGeodesicEdgeDensity, geodesicCurvature, curveCurvatureVector,
    (hs t ht).deriv_eq, hT.deriv_eq, hn (Ioo_subset_Icc_self ht)]

section Sides

variable {E EI EB : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Compare a face edge to its shared parametrization. Interior occurrences
are either the original path and conormal, or their reverse with the
opposite inward conormal. Boundary sides use the actual boundary path. -/
public theorem integral_signedGeodesicEdgeDensity_eq_orientedSideIntegral
    (inside insideNormal : EI → ℝ → E) (boundary boundaryNormal : EB → ℝ → E)
    (side : (EI × Fin 2) ⊕ EB) (γ n : ℝ → E)
    (hγ : EqOn γ (match side with
      | Sum.inl (e,j) => if j = 0 then inside e else fun t ↦ inside e (1-t)
      | Sum.inr e => boundary e) (Icc 0 1))
    (hn : EqOn n (match side with
      | Sum.inl (e,j) => if j = 0 then insideNormal e else fun t ↦ -insideNormal e (1-t)
      | Sum.inr e => boundaryNormal e) (Icc 0 1)) :
    (∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity γ n t) =
      orientedSideIntegral
        (fun e ↦ signedGeodesicEdgeDensity (inside e) (insideNormal e))
        (fun e ↦ signedGeodesicEdgeDensity (boundary e) (boundaryNormal e)) side := by
  cases side with
  | inl ej =>
    obtain ⟨e,j⟩ := ej
    by_cases hj : j = 0
    · simpa only [orientedSideIntegral, hj, ite_true] using
        integral_signedGeodesicEdgeDensity_congr hγ hn
    · have h := integral_signedGeodesicEdgeDensity_congr hγ hn
      simp only [hj, ite_false] at h
      rw [h]
      simp only [orientedSideIntegral, hj, ite_false]
      rw [intervalIntegral_reverse_signed_edge]
      exact intervalIntegral_geodesicCurvature_mul_speed_reverse_conormal (inside e) (insideNormal e)
  | inr e =>
    exact integral_signedGeodesicEdgeDensity_congr hγ hn

end Sides

section VertexFans

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (Module.finrank ℝ V = 2)]
variable {T VI VB : Type*} [Fintype T]
variable (vertex : T × Fin 3 → VI ⊕ VB) (angles : T × Fin 3 → ℝ)
variable (o : Orientation ℝ V (Fin 2))

/-- A cyclic list of oriented tangent sectors at an interior vertex gives
the actual sum of its incident face angles. The equivalence ties every
sector of the fan to exactly one of the incident face corners. -/
public theorem vertexAngleSum_eq_two_pi_of_interior_fan
    (v : VI) {m : ℕ} (ray : Fin (m + 2) → V)
    (corners : ((Fin (m + 1)) ⊕ Unit) ≃ {p : T × Fin 3 // vertex p = Sum.inl v})
    (hRay : ∀ i, ray i ≠ 0)
    (hOrder : StrictMono fun i ↦ angleNonnegativeRepresentative (o.oangle (ray 0) (ray i)))
    (hPos : ∀ i : Fin (m+1), 0 < o.areaForm (ray i.castSucc) (ray i.succ))
    (hClose : 0 < o.areaForm (ray (Fin.last (m+1))) (ray 0))
    (hAngle : ∀ i : Fin (m+1), angles (corners (Sum.inl i)).1 = angle (ray i.castSucc) (ray i.succ))
    (hLast : angles (corners (Sum.inr ())).1 = angle (ray (Fin.last (m+1))) (ray 0)) :
    vertexAngleSum vertex angles (Sum.inl v) = 2 * Real.pi := by
  classical
  unfold vertexAngleSum
  rw [← corners.sum_comp (fun p ↦ angles p.1), Fintype.sum_sum_type]
  simp only [hAngle, Fintype.sum_unique]
  rw [show (default : Unit) = () from rfl, hLast]
  exact sum_interior_fan_angles_eq_two_pi o ray hRay hOrder hPos hClose

/-- A smooth boundary link consists of the ordered tangent sectors between
two opposite rays. Those actual angles sum to half a turn. -/
public theorem vertexAngleSum_eq_pi_of_boundary_fan
    (v : VB) {m : ℕ} (ray : Fin (m+2) → V)
    (corners : Fin (m+1) ≃ {p : T × Fin 3 // vertex p = Sum.inr v})
    (hRay : ∀ i, ray i ≠ 0)
    (hOrder : StrictMono fun i ↦ angleNonnegativeRepresentative (o.oangle (ray 0) (ray i)))
    (hPos : ∀ i : Fin (m+1), 0 < o.areaForm (ray i.castSucc) (ray i.succ))
    (hEnd : SameRay ℝ (-ray 0) (ray (Fin.last (m+1))))
    (hAngle : ∀ i : Fin (m+1), angles (corners i).1 = angle (ray i.castSucc) (ray i.succ)) :
    vertexAngleSum vertex angles (Sum.inr v) = Real.pi := by
  classical
  unfold vertexAngleSum
  rw [← corners.sum_comp (fun p ↦ angles p.1)]
  simp only [hAngle]
  exact sum_boundary_fan_angles_eq_pi o ray hRay hOrder hPos hEnd

end VertexFans

end LeanGeometry.Ilmanen1995
