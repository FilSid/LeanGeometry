module

public import LeanGeometry.Ilmanen1995.SingleChartGaussBonnet
import all LeanGeometry.Ilmanen1995.PositiveMovingFrame

/-! # Extending physical triangle charts without changing their germs -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle
local notation "I" => Icc (0 : ℝ) 1
local notation "std" => Module.Basis.finTwoProd ℝ
local notation "frame" => (![(1,0),(0,1)] : Fin 2 → Plane)

/-- Extend a smooth map near the actual closed triangle. The cutoff
equals one on an open neighborhood of the entire triangle, including
its corners. Thus both physical edges and full derivatives there are
retained. -/
public theorem exists_contDiff_extension_near_standardTriangle
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : Plane → W} {U : Set Plane} {n : ℕ∞}
    (hU : IsOpen U) (hΔ : Δ ⊆ U) (hF : ContDiffOn ℝ n F U) :
    ∃ G : Plane → W, ContDiff ℝ n G ∧ ∀ z ∈ Δ, G =ᶠ[𝓝 z] F := by
  obtain ⟨V,hV,hΔV,hVcU,hVc⟩ :=
    exists_open_between_and_isCompact_closure isCompact_standardCoordinateTriangle hU hΔ
  obtain ⟨B,hB,hVB,hBU,_⟩ := exists_open_between_and_isCompact_closure hVc hU hVcU
  obtain ⟨χ,hχ,_,hχSupp,hχOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := n) hB isClosed_closure hVB
  have hSupp : tsupport χ ⊆ U := by rwa [tsupport,hχSupp]
  refine ⟨fun z ↦ χ z • F z,contDiff_smul_of_chart_support hU hχ hSupp hF,?_⟩
  intro z hz
  filter_upwards [hV.eventually_mem (hΔV hz)] with w hw
  exact (congrArg (fun s : ℝ ↦ s • F w) ((hχOne w).mp (subset_closure hw))).trans (one_smul ℝ _)

/-- Choose extensions simultaneously, retaining the germ at every
point of each physical reference triangle. -/
public theorem exists_global_smooth_triangle_faces
    {T : Type*} {q : T → Plane → Plane} {n : ℕ∞}
    (hq : ∀ i, ∃ U, IsOpen U ∧ Δ ⊆ U ∧ ContDiffOn ℝ n (q i) U) :
    ∃ Q : T → Plane → Plane, (∀ i, ContDiff ℝ n (Q i)) ∧
      ∀ i z, z ∈ Δ → Q i =ᶠ[𝓝 z] q i := by
  have hLocal (i : T) : ∃ Q : Plane → Plane, ContDiff ℝ n Q ∧ ∀ z ∈ Δ, Q =ᶠ[𝓝 z] q i := by
    obtain ⟨U,hU,hΔ,hC⟩ := hq i
    exact exists_contDiff_extension_near_standardTriangle hU hΔ hC
  choose Q hQ hNear using hLocal
  exact ⟨Q,hQ,hNear⟩

/-- The genuine corner and neighborhood data depend only on the
physical images of the closed reference triangles. -/
public def PlanarVertexNeighborhoods.congr_faces
    {T VI VB : Type*} {q Q : T → Plane → Plane} {vertex : T × Fin 3 → VI ⊕ VB}
    (d : PlanarVertexNeighborhoods q vertex) (hEq : ∀ i, EqOn (Q i) (q i) Δ) :
    PlanarVertexNeighborhoods Q vertex := by
  have hIm (i : T) : Q i '' Δ = q i '' Δ := (hEq i).image_eq
  have hCorner (k : Fin 3) : referenceTriangleCorner k ∈ Δ := by
    fin_cases k <;> norm_num [referenceTriangleCorner,standardCoordinateTriangle]
  refine ⟨d.position,d.injective_position,?_,?_,?_,?_⟩
  · intro c
    rw [hEq c.1 (hCorner (c.2+1))]
    exact d.position_corner c
  · intro v i h
    rw [hIm] at h
    obtain ⟨k,hk⟩ := d.incident_corner v i h
    exact ⟨k,(hEq i (hCorner k)).trans hk⟩
  · intro v
    simp_rw [hIm]
    exact d.interior_nhds v
  · intro v
    simp_rw [hIm]
    exact d.boundary_nhds v

/-- The material boundary integral for actual face charts smooth on
neighborhoods of the reference triangles. The proof extends each
chart without moving its face, its induced angles or its edge arcs,
then invokes the single-chart shared-edge theorem. -/
public theorem integral_planarImmersion_gauss_add_edges_eq_euler_of_local_faces
    {E T EI EB VI VB : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype T] [Fintype EI] [Fintype EB] [Fintype VI] [Fintype VB]
    (X : Plane → E) (hX : ContDiff ℝ 3 X) (hImm : ∀ x, Injective (fderiv ℝ X x))
    (q : T → Plane → Plane)
    (hq : ∀ i, ∃ U, IsOpen U ∧ Δ ⊆ U ∧ ContDiffOn ℝ 2 (q i) U)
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
  obtain ⟨Q,hQ,hNear⟩ := exists_global_smooth_triangle_faces hq
  have hEq (i : T) : EqOn (Q i) (q i) Δ := fun z hz ↦ (hNear i z hz).eq_of_nhds
  have hInj (i : T) : InjOn (Q i) Δ := (hqInj i).congr (hEq i).symm
  have hPositive (i : T) (z : Plane) (hz : z ∈ Δ) :
      0 < (std).det (fun j ↦ fderiv ℝ (Q i) z (frame j)) := by
    rw [(hNear i z hz).fderiv_eq]
    exact hPos i z hz
  have hDisjoint' : Pairwise (Disjoint on fun i ↦ Q i '' interior Δ) := by
    intro i j hn
    change Disjoint (Q i '' interior Δ) (Q j '' interior Δ)
    rw [((hEq i).mono interior_subset).image_eq,((hEq j).mono interior_subset).image_eq]
    exact hDisjoint hn
  have hInside' : cut ⊆ ⋃ i, Q i '' Δ := by simpa only [(hEq _).image_eq] using hInside
  have hRemoved' : (⋃ i, Q i '' Δ) \ cut ⊆ ⋃ i, Q i '' frontier Δ := by
    have hFront : frontier Δ ⊆ Δ :=
      frontier_subset_closure.trans isCompact_standardCoordinateTriangle.isClosed.closure_eq.subset
    simpa only [(hEq _).image_eq,((hEq _).mono hFront).image_eq] using hRemoved
  let edgeQ (c : T × Fin 3) := Q c.1 ∘ coordinateTriangleEdge c.2
  have hE (c : T × Fin 3) : EqOn (edgeQ c) (edge c) I :=
    fun t ht ↦ hEq c.1 (coordinateTriangleEdge_mem c.2 ht)
  have hSeam' (e : EI) :
      EqOn (edgeQ (sides.symm (.inl (e,1)))) (fun t ↦ edgeQ (sides.symm (.inl (e,0))) (1-t)) I := by
    intro t ht
    exact (hE _ ht).trans ((hSeam e ht).trans
      ((hE _ ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩).symm))
  have hGB := integral_planarImmersion_gauss_add_edges_eq_euler_of_vertex_neighborhoods
    X hX hImm Q hQ hInj hPositive hDisjoint' cut hInside' hRemoved' sides tail hTail vertex
    (d.congr_faces hEq) hSeam'
  convert hGB using 2
  exact Finset.sum_congr rfl fun e _ ↦ integral_planarImmersionPath_geodesic_eq_of_eqOn X (hE _).symm

end LeanGeometry.Ilmanen1995
