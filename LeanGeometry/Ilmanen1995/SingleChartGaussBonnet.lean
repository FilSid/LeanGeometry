module

public import LeanGeometry.Ilmanen1995.PeriodicCollarGaussBonnet
public import LeanGeometry.Ilmanen1995.ImmersedVertexAngleSums

/-! # Single-chart Gauss–Bonnet from material vertex neighborhoods -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function MeasureTheory Set
open scoped BigOperators ContDiff

local notation "Plane" => ℝ × ℝ
local notation "Circle₁" => AddCircle (1 : ℝ)
local notation "Δ" => standardCoordinateTriangle
local notation "I" => Icc (0 : ℝ) 1
local notation "std" => Module.Basis.finTwoProd ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {V E T EI EB VI VB : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype T] [Fintype EI] [Fintype EB] [Fintype VI] [Fintype VB]

/-- Single-chart shared-edge Gauss–Bonnet. The closed triangle family
has genuine corner incidence and covers an interior or regular
one-sided neighborhood at each labeled vertex. The resulting
induced angle sums enter the global equality. -/
public theorem integral_planarImmersion_gauss_add_edges_eq_euler_of_vertex_neighborhoods
    (X : Plane → E) (hX : ContDiff ℝ 3 X) (hImm : ∀ z, Injective (fderiv ℝ X z))
    (q : T → Plane → Plane) (hq : ∀ i, ContDiff ℝ 2 (q i))
    (hqInj : ∀ i, InjOn (q i) Δ)
    (hPos : ∀ i, ∀ z ∈ Δ, 0 < (std).det (fun j ↦ fderiv ℝ (q i) z (frame j)))
    (hDisjoint : Pairwise (Disjoint on fun i ↦ q i '' interior Δ))
    (cut : Set Plane) (hInside : cut ⊆ ⋃ i, q i '' Δ)
    (hRemoved : (⋃ i, q i '' Δ) \ cut ⊆ ⋃ i, q i '' frontier Δ)
    (sides : T × Fin 3 ≃ (EI × Fin 2) ⊕ EB)
    (tail : EB → VB) (hTail : ∀ v : VB, ∃! e, tail e = v)
    (vertex : T × Fin 3 → VI ⊕ VB) (d : PlanarVertexNeighborhoods q vertex) :
    let edge (c : T × Fin 3) := q c.1 ∘ coordinateTriangleEdge c.2
    (∀ e : EI,
      EqOn (edge (sides.symm (Sum.inl (e,1)))) (fun t ↦ edge (sides.symm (Sum.inl (e,0))) (1-t)) I) →
    (∫ x in cut, planarImmersionGaussCurvature X x ∂(volume.withDensity (coareaAreaDensity X univ))) +
      (∑ e : EB, ∫ s in (0 : ℝ)..1,
        signedGeodesicEdgeDensity (X ∘ edge (sides.symm (Sum.inr e)))
          (planarImmersionPathConormal X (edge (sides.symm (Sum.inr e)))) s) =
      2 * Real.pi * ((Fintype.card VI : ℝ) + Fintype.card VB -
        Fintype.card EI - Fintype.card EB + Fintype.card T) := by
  intro edge hSeam
  obtain ⟨hIntFan,hBdFan⟩ := vertexAngleSums_of_planarVertexNeighborhoods X
    (hX.of_le (by decide)) hImm (fun i ↦ (hq i).of_le (by decide)) hqInj hPos hDisjoint d
  exact integral_planarImmersion_gauss_add_edges_eq_euler X hX hImm q hq hqInj hPos
    hDisjoint cut hInside hRemoved sides tail hTail vertex hSeam hIntFan hBdFan

/-- For the same single-chart vertex geometry, the exact outer
side readout of a periodic collar replaces the boundary sum
by the integral along its zero section. -/
public theorem integral_planarImmersion_gauss_add_collarPeriod_eq_euler_of_vertex_neighborhoods
    (o : V ≃L[ℝ] Plane) (e : OpenPartialHomeomorph V (Circle₁ × ℝ))
    (hZero : ∀ θ : Circle₁, (θ,0) ∈ e.target)
    (hAngle : ContDiffOn ℝ 1
      (fun x ↦ (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero) (e x).1 : ℂ))
      e.source)
    (hHeight : ContDiffOn ℝ 1 (fun x ↦ (e x).2) e.source)
    (hInv : ContDiffOn ℝ 2 (fun z : Plane ↦ e.symm ((z.1 : Circle₁),z.2))
      {z : Plane | ((z.1 : Circle₁),z.2) ∈ e.target})
    (X : Plane → E) (hX : ContDiff ℝ 3 X) (hImm : ∀ x, Injective (fderiv ℝ X x))
    {m : ℕ} (nodes : Fin (m+1) → ℝ) (hNodes : StrictMono nodes)
    (p q : Fin m → V) (r : Fin m → ℕ) (f : ∀ i, Fin (r i+1) → ℝ)
    (hf : ∀ i, StrictMono (f i) ∧ f i 0 = 0 ∧ f i (Fin.last (r i)) = 1)
    (θ : Fin m → V → ℝ)
    (hθ : ∀ i, ContinuousOn (θ i ∘ lineMap (p i) (q i)) I ∧
      StrictMonoOn (θ i ∘ lineMap (p i) (q i)) I ∧
      θ i (p i) = nodes i.castSucc ∧ θ i (q i) = nodes i.succ ∧
      ∀ t ∈ I, ((θ i (lineMap (p i) (q i) t) : ℝ) : Circle₁) = (e (lineMap (p i) (q i) t)).1)
    (param : T → Plane → Plane) (hParam : ∀ i, ContDiff ℝ 2 (param i))
    (hInj : ∀ i, InjOn (param i) Δ)
    (hPos : ∀ i, ∀ z ∈ Δ, 0 < (std).det (fun j ↦ fderiv ℝ (param i) z (frame j)))
    (hDisjoint : Pairwise (Disjoint on fun i ↦ param i '' interior Δ))
    (cut : Set Plane) (hInside : cut ⊆ ⋃ i, param i '' Δ)
    (hRemoved : (⋃ i, param i '' Δ) \ cut ⊆ ⋃ i, param i '' frontier Δ)
    (sides : T × Fin 3 ≃ (EI × Fin 2) ⊕ EB) (outer : (Σ i, Fin (r i)) ≃ EB)
    (tail : EB → VB) (hTail : ∀ v : VB, ∃! e, tail e = v)
    (vertex : T × Fin 3 → VI ⊕ VB) (d : PlanarVertexNeighborhoods param vertex) :
    let u (i : Fin m) (j : Fin (r i)) := lineMap (p i) (q i) (f i j.castSucc)
    let v (i : Fin m) (j : Fin (r i)) := lineMap (p i) (q i) (f i j.succ)
    let face (i : Fin m) (j : Fin (r i)) :=
      orientPeriodicCollarChart o e (periodicCollarBandFace e (u i j) (v i j) true)
    let side := (periodicCollarOrientationSidePerm o e).symm 0
    let outerEdge (i : Fin m) (j : Fin (r i)) := o ∘ face i j ∘ coordinateTriangleEdge side
    let z (s : ℝ) := o (e.symm ((s : Circle₁),0))
    let J := orientedPlaneJacobian o (fun w : Plane ↦ e.symm ((w.1 : Circle₁),w.2)) 0
    let edge (c : T × Fin 3) := param c.1 ∘ coordinateTriangleEdge c.2
    (∀ i j, ∃ U, IsOpen U ∧ Δ ⊆ U ∧ ContDiffOn ℝ 2 (face i j) U ∧
      ∀ x ∈ Δ, Injective (fderiv ℝ (face i j) x)) →
    (∀ i j, EqOn (edge (sides.symm (Sum.inr (outer ⟨i,j⟩)))) (outerEdge i j) I) →
    (∀ a : EI,
      EqOn (edge (sides.symm (Sum.inl (a,1)))) (fun t ↦ edge (sides.symm (Sum.inl (a,0))) (1-t)) I) →
    (∫ x in cut, planarImmersionGaussCurvature X x ∂(volume.withDensity (coareaAreaDensity X univ))) +
      (∫ t in (nodes 0)..(nodes (Fin.last m)),
        signedGeodesicEdgeDensity (X ∘ z)
          (fun t ↦ (if 0 < J then (-1 : ℝ) else 1) • planarImmersionPathConormal X z t) t) =
      2 * Real.pi * ((Fintype.card VI : ℝ) + Fintype.card VB -
        Fintype.card EI - Fintype.card EB + Fintype.card T) := by
  intro u v face side outerEdge z J edge hFace hBoundary hSeam
  obtain ⟨hIntFan,hBdFan⟩ := vertexAngleSums_of_planarVertexNeighborhoods X
    (hX.of_le (by decide)) hImm (fun i ↦ (hParam i).of_le (by decide)) hInj hPos hDisjoint d
  exact integral_planarImmersion_gauss_add_collarPeriod_eq_euler
    o e hZero hAngle hHeight hInv X hX hImm nodes hNodes p q r f hf θ hθ
    param hParam hInj hPos hDisjoint cut hInside hRemoved sides outer tail hTail vertex
    hFace hBoundary hSeam hIntFan hBdFan

end LeanGeometry.Ilmanen1995
