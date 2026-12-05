module

public import LeanGeometry.Ilmanen1995.TriangulatedMaterialArea
public import LeanGeometry.Ilmanen1995.TriangulatedBoundary
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Algebra.BigOperators.Fin

/-! # Gauss–Bonnet gluing on a boundary-adapted material cut

In the geometric assembly the faces use the actual material chart
measure, the edges use their ambient velocity and inward conormal,
and the vertices use ordered tangent rays. The face-local identity
is supplied in the coordinate chart so the assembly is independent
of the implementation of that identity.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function InnerProductGeometry MeasureTheory Set
open LeanGeometry.Huisken1990 (surfaceDensity)
open scoped BigOperators ContDiff

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

/-- Oriented tangent rays and a cyclic incidence list at an interior
vertex. The closing sector goes from the last ray to the first. -/
public structure InteriorVertexFan {V C : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (Module.finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2)) (α : C → ℝ) where
  n : ℕ
  ray : Fin (n + 2) → V
  corner : (Fin (n + 1) ⊕ Unit) ≃ C
  nonzero : ∀ i, ray i ≠ 0
  order : StrictMono fun i ↦ angleNonnegativeRepresentative (o.oangle (ray 0) (ray i))
  positive : ∀ i : Fin (n + 1), 0 < o.areaForm (ray i.castSucc) (ray i.succ)
  closing : 0 < o.areaForm (ray (Fin.last (n + 1))) (ray 0)
  agrees : ∀ i : Fin (n + 1), α (corner (Sum.inl i)) = angle (ray i.castSucc) (ray i.succ)
  agreesLast : α (corner (Sum.inr ())) = angle (ray (Fin.last (n + 1))) (ray 0)

/-- Oriented tangent rays through a smooth boundary vertex. The two
boundary directions lie on opposite rays in the same tangent line. -/
public structure BoundaryVertexFan {V C : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (Module.finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2)) (α : C → ℝ) where
  n : ℕ
  ray : Fin (n + 2) → V
  corner : Fin (n + 1) ≃ C
  nonzero : ∀ i, ray i ≠ 0
  order : StrictMono fun i ↦ angleNonnegativeRepresentative (o.oangle (ray 0) (ray i))
  positive : ∀ i : Fin (n + 1), 0 < o.areaForm (ray i.castSucc) (ray i.succ)
  opposite : SameRay ℝ (-ray 0) (ray (Fin.last (n + 1)))
  agrees : ∀ i : Fin (n + 1), α (corner i) = angle (ray i.castSucc) (ray i.succ)

/-- A chart-local Gauss–Bonnet identity on every face assembles to the
open material cut. Overlap nullity, curve reversal and vertex angle sums
are consequences of the stated geometric data. The cut's boundary is
represented by the exterior side occurrences. -/
public theorem integral_gauss_add_boundary_eq_euler_of_material_triangles
    {M E V T EI EB VI VB : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = 2)]
    [Fintype T] [Fintype EI] [Fintype EB] [Fintype VI] [Fintype VB]
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (a : T → OpenPartialHomeomorph M Plane) (p : T → Plane → M)
    (hp : ∀ i, Measurable (p i)) (hInv : ∀ i, EqOn (p i) (a i).symm (a i).target)
    (F : T → Plane → E) (hF : ∀ i, ContDiffOn ℝ 1 (F i) (a i).target)
    (hμ : ∀ i,
      μ.restrict (a i).source = (volume.withDensity (coareaAreaDensity (F i) (a i).target)).map (p i))
    (q : T → Plane → Plane) (hq : ∀ i, DifferentiableOn ℝ (q i) standardCoordinateTriangle)
    (hImage : ∀ i, MapsTo (q i) standardCoordinateTriangle (a i).target)
    (hDisjoint : Pairwise (Disjoint on fun i ↦ (p i ∘ q i) '' interior standardCoordinateTriangle))
    (cut : Set M) (hInside : cut ⊆ ⋃ i, (p i ∘ q i) '' standardCoordinateTriangle)
    (hBoundary : (⋃ i, (p i ∘ q i) '' standardCoordinateTriangle) \ cut ⊆
      ⋃ i, (p i ∘ q i) '' frontier standardCoordinateTriangle)
    (K : M → ℝ) (hKMeas : Measurable K)
    (hK : ContinuousOn K (⋃ i, (p i ∘ q i) '' standardCoordinateTriangle))
    (sides : T × Fin 3 ≃ (EI × Fin 2) ⊕ EB)
    (inside insideNormal : EI → ℝ → E) (boundary boundaryNormal : EB → ℝ → E)
    (γ n : T → Fin 3 → ℝ → E)
    (hγ : ∀ i j, EqOn (γ i j) (match sides (i,j) with
      | Sum.inl (e,k) => if k = 0 then inside e else fun t ↦ inside e (1-t)
      | Sum.inr e => boundary e) (Icc 0 1))
    (hn : ∀ i j, EqOn (n i j) (match sides (i,j) with
      | Sum.inl (e,k) => if k = 0 then insideNormal e else fun t ↦ -insideNormal e (1-t)
      | Sum.inr e => boundaryNormal e) (Icc 0 1))
    (tail : EB → VB) (hTail : ∀ v : VB, ∃! e, tail e = v)
    (vertex : T × Fin 3 → VI ⊕ VB) (angles : T × Fin 3 → ℝ) (o : Orientation ℝ V (Fin 2))
    (interiorFan : ∀ v : VI, InteriorVertexFan
      (C := {c // vertex c = Sum.inl v}) o (fun c ↦ angles c.1))
    (boundaryFan : ∀ v : VB, BoundaryVertexFan
      (C := {c // vertex c = Sum.inr v}) o (fun c ↦ angles c.1))
    (hFace : ∀ i : T,
      (∫ z in q i '' standardCoordinateTriangle, K (p i z) * surfaceDensity (F i) frame z) +
        (∑ j : Fin 3, ∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (γ i j) (n i j) t) +
        (∑ j : Fin 3, (Real.pi - angles (i,j))) = 2 * Real.pi) :
    (∫ x in cut, K x ∂μ) + (∑ e : EB, ∫ t in (0 : ℝ)..1,
        signedGeodesicEdgeDensity (boundary e) (boundaryNormal e) t) =
      2 * Real.pi * ((Fintype.card VI : ℝ) + Fintype.card VB -
        Fintype.card EI - Fintype.card EB + Fintype.card T) := by
  let D := standardCoordinateTriangle
  let S (i : T) := (p i ∘ q i) '' D
  have hD (i : T) : IsCompact (q i '' D) :=
    isCompact_standardCoordinateTriangle.image_of_continuousOn (hq i).continuousOn
  obtain ⟨hS,hOverlap⟩ := compact_aedisjoint_material_triangle_images
    μ a p hp hInv F hμ q hq hImage hDisjoint
  have hInt : IntegrableOn K (⋃ i, S i) μ := hK.integrableOn_compact (isCompact_iUnion hS)
  have hIntFan (v : VI) : vertexAngleSum vertex angles (Sum.inl v) = 2 * Real.pi := by
    let f := interiorFan v
    exact vertexAngleSum_eq_two_pi_of_interior_fan vertex angles o v f.ray f.corner
      f.nonzero f.order f.positive f.closing f.agrees f.agreesLast
  have hBdryFan (v : VB) : vertexAngleSum vertex angles (Sum.inr v) = Real.pi := by
    let f := boundaryFan v
    exact vertexAngleSum_eq_pi_of_boundary_fan vertex angles o v f.ray f.corner
      f.nonzero f.order f.positive f.opposite f.agrees
  have hI := integral_gauss_add_boundary_eq_euler_of_triangulation_data μ S K
    (fun i ↦ (hS i).isClosed.measurableSet.nullMeasurableSet) hOverlap hInt sides
    (fun e ↦ signedGeodesicEdgeDensity (inside e) (insideNormal e))
    (fun e ↦ signedGeodesicEdgeDensity (boundary e) (boundaryNormal e))
    tail hTail vertex angles hIntFan hBdryFan (fun i ↦ ?_)
  · rw [setIntegral_congr_set (material_open_cut_ae_eq_of_triangle_cover
      μ a p hp hInv F hμ q hq hImage hInside hBoundary)]
    exact hI
  · have hi : (∫ x in S i, K x ∂μ) =
        ∫ z in q i '' D, K (p i z) * surfaceDensity (F i) frame z := by
      simpa only [S, image_comp] using integral_material_chart_image_eq_integral_surfaceDensity
        μ (a i) (p i) (hp i) (hInv i) (F i) (hF i) (hμ i) (hD i)
        (image_subset_iff.mpr (hImage i)) K hKMeas
    rw [hi]
    have hSide (j : Fin 3) :
        (∫ t in (0 : ℝ)..1, signedGeodesicEdgeDensity (γ i j) (n i j) t) =
          orientedSideIntegral
            (fun e ↦ signedGeodesicEdgeDensity (inside e) (insideNormal e))
            (fun e ↦ signedGeodesicEdgeDensity (boundary e) (boundaryNormal e)) (sides (i,j)) := by
      have hcurve := hγ i j
      have hnormal := hn i j
      generalize hs : sides (i,j) = s at hcurve hnormal ⊢
      obtain ⟨e,k⟩ | e := s
      · exact integral_signedGeodesicEdgeDensity_eq_orientedSideIntegral
          inside insideNormal boundary boundaryNormal (Sum.inl (e,k)) _ _ hcurve hnormal
      · exact integral_signedGeodesicEdgeDensity_eq_orientedSideIntegral
          inside insideNormal boundary boundaryNormal (Sum.inr e) _ _ hcurve hnormal
    simp_rw [← hSide]
    exact hFace i

end LeanGeometry.Ilmanen1995
