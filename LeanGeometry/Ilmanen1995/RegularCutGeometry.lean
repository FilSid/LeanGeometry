module

public import LeanGeometry.Ilmanen1995.SmoothTriangulatedCut
public import LeanGeometry.Ilmanen1995.MaterialBoundaryIntegrals
public import LeanGeometry.Ilmanen1995.AmbientCurvatureScaling
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum

/-! # Finite geometric data of a regular cut

The face and boundary data in this file contain charts, paths and incidence
conditions. Their signed curvature and arclength integral identities are
proved from those data.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function InnerProductGeometry MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "TangentPlane" => EuclideanSpace ℝ (Fin 2)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

public instance instFactFinrankEuclideanSurface : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨by rw [finrank_euclideanSpace, Fintype.card_fin]⟩

variable {M E : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The finite chart geometry of a material cut. Incidence along a seam is
in the material manifold. Frame orientation is required separately on
each face and need not provide a global orientation of the surface. -/
public structure MaterialCutTriangles (a : ℕ → OpenPartialHomeomorph M Plane)
    (p : ℕ → Plane → M) (X : M → E) (cut : Set M) where
  faces : ℕ
  interiorEdges : ℕ
  boundaryEdges : ℕ
  interiorVertices : ℕ
  boundaryVertices : ℕ
  chart : Fin faces → ℕ
  param : Fin faces → Plane → Plane
  smoothParam : ∀ i, ContDiff ℝ 2 (param i)
  injection : ∀ i, InjOn (param i) standardCoordinateTriangle
  intoChart : ∀ i, MapsTo (param i) standardCoordinateTriangle (a (chart i)).target
  disjoint : Pairwise (Disjoint on fun i ↦ (p (chart i) ∘ param i) '' interior standardCoordinateTriangle)
  cover : cut = ⋃ i, (p (chart i) ∘ param i) '' standardCoordinateTriangle
  extension : Fin faces → Plane → E
  smoothExtension : ∀ i, ContDiff ℝ 3 (extension i)
  agrees : ∀ i, EqOn (extension i) (X ∘ p (chart i)) (a (chart i)).target
  basis : Fin faces → Plane → Module.Basis (Fin 2) ℝ Plane
  field : Fin faces → Fin 2 → Plane → Plane
  smoothField : ∀ i j, ContDiff ℝ 2 (field i j)
  fieldAt : ∀ i, ∀ z ∈ param i '' standardCoordinateTriangle, ∀ j, field i j z = basis i z j
  orthonormal : ∀ i, ∀ z ∈ param i '' standardCoordinateTriangle,
    ∀ᶠ w in 𝓝 z, Orthonormal ℝ (fun j ↦ fderiv ℝ (extension i) w (field i j w))
  positive : ∀ i, ∀ z ∈ standardCoordinateTriangle,
    0 < (basis i (param i z)).det (fun j ↦ fderiv ℝ (param i) z (frame j))
  sides : Fin faces × Fin 3 ≃ (Fin interiorEdges × Fin 2) ⊕ Fin boundaryEdges
  inside : Fin interiorEdges → ℝ → M
  insideNormal : Fin interiorEdges → ℝ → E
  boundary : Fin boundaryEdges → ℝ → M
  boundaryNormal : Fin boundaryEdges → ℝ → E
  seam : ∀ i j, EqOn (p (chart i) ∘ param i ∘ coordinateTriangleEdge j)
    (match sides (i,j) with
    | Sum.inl (e,k) => if k = 0 then inside e else fun t ↦ inside e (1-t)
    | Sum.inr e => boundary e) (Icc 0 1)
  tail : Fin boundaryEdges → Fin boundaryVertices
  uniqueTail : ∀ v, ∃! e, tail e = v
  vertex : Fin faces × Fin 3 → Fin interiorVertices ⊕ Fin boundaryVertices
  orientation : Orientation ℝ TangentPlane (Fin 2)
  normalSeam :
    let σ (i : Fin faces) (j : Fin 3) := param i ∘ coordinateTriangleEdge j
    let γ (i : Fin faces) (j : Fin 3) := extension i ∘ σ i j
    let U (i : Fin faces) (z : Plane) := fderiv ℝ (extension i) z (field i 0 z)
    let W (i : Fin faces) (z : Plane) := fderiv ℝ (extension i) z (field i 1 z)
    let n (i : Fin faces) (j : Fin 3) := orientedEdgeConormal (γ i j) (U i ∘ σ i j) (W i ∘ σ i j)
    ∀ i j, EqOn (n i j)
      (match sides (i,j) with
      | Sum.inl (e,k) => if k = 0 then insideNormal e else fun t ↦ -insideNormal e (1-t)
      | Sum.inr e => boundaryNormal e) (Icc 0 1)
  interiorFans :
    let γ (i : Fin faces) (j : Fin 3) := extension i ∘ param i ∘ coordinateTriangleEdge j
    let α (c : Fin faces × Fin 3) := angle (-(deriv (γ c.1 c.2) 1)) (deriv (γ c.1 (c.2+1)) 0)
    ∀ v : Fin interiorVertices, InteriorVertexFan (C := {c // vertex c = Sum.inl v})
      orientation (fun c ↦ α c.1)
  boundaryFans :
    let γ (i : Fin faces) (j : Fin 3) := extension i ∘ param i ∘ coordinateTriangleEdge j
    let α (c : Fin faces × Fin 3) := angle (-(deriv (γ c.1 c.2) 1)) (deriv (γ c.1 (c.2+1)) 0)
    ∀ v : Fin boundaryVertices, BoundaryVertexFan (C := {c // vertex c = Sum.inr v})
      orientation (fun c ↦ α c.1)

variable {a : ℕ → OpenPartialHomeomorph M Plane} {p : ℕ → Plane → M} {X : M → E} {cut : Set M}

/-- The Euler count used by the given triangulation. -/
@[expose] public def MaterialCutTriangles.euler (d : MaterialCutTriangles a p X cut) : ℤ :=
  (d.interiorVertices : ℤ) + d.boundaryVertices - d.interiorEdges - d.boundaryEdges + d.faces

/-- Gauss–Bonnet for one geometric cut, using the area and curvature
identifications on the ambient countable atlas. The finite face chart
extensions need no additional measure or curvature identification. -/
public theorem MaterialCutTriangles.gaussBonnet [T2Space M] [BorelSpace M]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (d : MaterialCutTriangles a p X cut) (hp : ∀ i, Measurable (p i))
    (hInv : ∀ i, EqOn (p i) (a i).symm (a i).target)
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ i, μ.restrict (a i).source =
      (volume.withDensity (coareaAreaDensity (X ∘ p i) (a i).target)).map (p i))
    (H : M → E) (A₂ : M → ℝ) (hHMeas : Measurable H) (hAMeas : Measurable A₂)
    (hHCont : ContinuousOn H cut) (hACont : ContinuousOn A₂ cut)
    (hH : ∀ i, ∀ z ∈ (a i).target, H (p i z) = chartMeanCurvatureVector (X ∘ p i) frame z)
    (hA : ∀ i, ∀ z ∈ (a i).target,
      A₂ (p i z) = chartSecondFundamentalSq (X ∘ p i) (Module.Basis.finTwoProd ℝ) z) :
    (∫ x in cut, (‖H x‖ ^ 2 - A₂ x) / 2 ∂μ) +
      (∑ e : Fin d.boundaryEdges, ∫ t in (0 : ℝ)..1,
        signedGeodesicEdgeDensity (X ∘ d.boundary e) (d.boundaryNormal e) t) =
      2 * Real.pi * (d.euler : ℝ) := by
  have hμ' (i : Fin d.faces) : μ.restrict (a (d.chart i)).source =
      (volume.withDensity (coareaAreaDensity (d.extension i) (a (d.chart i)).target)).map (p (d.chart i)) := by
    rw [coareaAreaDensity_congr_of_eqOn_open (a (d.chart i)).open_target (d.agrees i)]
    exact hμ (d.chart i)
  have hEq (i : Fin d.faces) (z : Plane) (hz : z ∈ d.param i '' standardCoordinateTriangle) :
      d.extension i =ᶠ[𝓝 z] X ∘ p (d.chart i) := by
    obtain ⟨w,hw,rfl⟩ := hz
    exact ((a (d.chart i)).open_target.eventually_mem (d.intoChart i hw)).mono (fun _ hz ↦ d.agrees i hz)
  have h := integral_gauss_add_boundary_eq_euler_of_smooth_material_triangles μ X
    (a ∘ d.chart) (p ∘ d.chart) (fun i ↦ hp (d.chart i)) (fun i ↦ hInv (d.chart i))
    d.extension d.smoothExtension d.agrees hμ' d.param d.smoothParam d.injection d.intoChart
    d.disjoint cut d.cover d.basis d.field d.smoothField d.fieldAt d.orthonormal d.positive
    H A₂ hHMeas hAMeas hHCont hACont
    (fun i z hz ↦ (hH (d.chart i) z (image_subset_iff.mpr (d.intoChart i) hz)).trans
      (chartMeanCurvatureVector_congr_of_eventuallyEq (hEq i z hz) frame).symm)
    (fun i z hz ↦ (hA (d.chart i) z (image_subset_iff.mpr (d.intoChart i) hz)).trans
      (chartSecondFundamentalSq_congr_of_eventuallyEq (hEq i z hz) _).symm)
    d.sides d.inside d.insideNormal d.boundary d.boundaryNormal
    (fun i j t ht ↦ by
      have hh := d.seam i j ht
      dsimp only [Function.comp_apply] at hh ⊢
      generalize hEdge : d.sides (i,j) = u at hh ⊢
      obtain ⟨e,k⟩ | e := u
      · by_cases hk : k = 0 <;> simpa only [hk, ite_true, ite_false] using hh
      · exact hh)
    d.tail d.uniqueTail d.vertex d.orientation
    (fun i j t ht ↦ by
      have hh := d.normalSeam i j ht
      dsimp only at hh ⊢
      generalize hEdge : d.sides (i,j) = u at hh ⊢
      obtain ⟨e,k⟩ | e := u
      · by_cases hk : k = 0 <;> simpa only [hk, ite_true, ite_false] using hh
      · exact hh)
    d.interiorFans d.boundaryFans
  simpa only [Fintype.card_fin, MaterialCutTriangles.euler, Int.cast_add, Int.cast_sub, Int.cast_natCast] using h

/-- Closed parametrizations of the boundary of a material cut and their
positive subdivisions along the exterior edges of its triangulation. -/
public structure MaterialCutPeriods (ρ : M → ℝ) (u : ℝ) (κ kg : M → ℝ)
    (d : MaterialCutTriangles a p X cut) where
  components : ℕ
  path : Fin components → ℝ → M
  start : Fin components → ℝ
  stop : Fin components → ℝ
  continuousPath : ∀ i, Continuous (path i)
  interval : ∀ i, start i < stop i
  smoothImage : ∀ i, ContDiff ℝ 2 (X ∘ path i)
  regular : ∀ i s, s ∈ Icc (start i) (stop i) → deriv (X ∘ path i) s ≠ 0
  closed : ∀ i, path i (stop i) = path i (start i)
  closedTangent : ∀ i, NormedSpace.normalize (deriv (X ∘ path i) (stop i)) =
    NormedSpace.normalize (deriv (X ∘ path i) (start i))
  level : ∀ i s, ρ (path i s) = u
  injectivePeriod : ∀ i, InjOn (path i) (Ioc (start i) (stop i))
  disjointPeriods : Pairwise (Disjoint on fun i ↦ path i '' Ioc (start i) (stop i))
  cover : ρ ⁻¹' {u} ⊆ ⋃ i, path i '' Ioc (start i) (stop i)
  smoothCoordinate : ∀ i (e : OpenPartialHomeomorph M Plane),
    (∀ j, ContDiffOn ℝ 1 ((a j).symm.trans e) ((a j).symm.trans e).source) →
    ContDiffOn ℝ 1 (Prod.snd ∘ e ∘ path i) (path i ⁻¹' e.source)
  inward : Fin components → ℝ → E
  continuousInward : ∀ i, ContinuousOn (inward i) (Icc (start i) (stop i))
  unitInward : ∀ i s, s ∈ Ioc (start i) (stop i) → ‖inward i s‖ = 1
  signedCurvature : ∀ i s, s ∈ Ioc (start i) (stop i) →
    kg (path i s) = geodesicCurvature (X ∘ path i) (inward i) s
  totalCurvature : ∀ i s, s ∈ Ioc (start i) (stop i) →
    κ (path i s) = ‖curveCurvatureVector (X ∘ path i) s‖
  edgeCount : Fin components → ℕ
  nodes : ∀ i, Fin (edgeCount i + 1) → ℝ
  increasing : ∀ i, StrictMono (nodes i)
  first : ∀ i, nodes i 0 = start i
  last : ∀ i, nodes i (Fin.last (edgeCount i)) = stop i
  edges : (Σ i, Fin (edgeCount i)) ≃ Fin d.boundaryEdges
  edgePath : ∀ i (j : Fin (edgeCount i)),
    let l := nodes i j.castSucc
    let r := nodes i j.succ
    EqOn (d.boundary (edges ⟨i,j⟩)) (fun t ↦ path i (l + (r-l)*t)) (Icc 0 1)
  edgeInward : ∀ i (j : Fin (edgeCount i)),
    let l := nodes i j.castSucc
    let r := nodes i j.succ
    EqOn (d.boundaryNormal (edges ⟨i,j⟩)) (fun t ↦ inward i (l + (r-l)*t)) (Icc 0 1)

/-- The signed Gauss–Bonnet identity and the boundary total-curvature
inequality for the actual coarea slice of a geometric cut. The local
regular-chart restrictions identify the slice; the global arclength
identity and both curvature integrals follow in the proof. -/
public theorem MaterialCutPeriods.regularCutData [T2Space M] [BorelSpace M]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ρ : M → ℝ} {u : ℝ} {κ kg : M → ℝ} {d : MaterialCutTriangles a p X cut}
    (periods : MaterialCutPeriods ρ u κ kg d)
    (hp : ∀ i, Measurable (p i)) (hInv : ∀ i, EqOn (p i) (a i).symm (a i).target)
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ i, μ.restrict (a i).source =
      (volume.withDensity (coareaAreaDensity (X ∘ p i) (a i).target)).map (p i))
    (H : M → E) (A₂ : M → ℝ) (hHMeas : Measurable H) (hAMeas : Measurable A₂)
    (hHCont : ContinuousOn H cut) (hACont : ContinuousOn A₂ cut)
    (hH : ∀ i, ∀ z ∈ (a i).target, H (p i z) = chartMeanCurvatureVector (X ∘ p i) frame z)
    (hA : ∀ i, ∀ z ∈ (a i).target,
      A₂ (p i z) = chartSecondFundamentalSq (X ∘ p i) (Module.Basis.finTwoProd ℝ) z)
    (hκ : Measurable κ) (hkg : Measurable kg)
    (ρ' : M → ℝ) (hρ' : Measurable ρ') (hLevel : ρ' ⁻¹' {u} = ρ ⁻¹' {u})
    (e : ℕ → OpenPartialHomeomorph M Plane) (p' : ℕ → Plane → M)
    (he : ∀ j, EqOn (Prod.fst ∘ e j) ρ' (e j).source)
    (hp' : ∀ j, Measurable (p' j)) (hInv' : ∀ j, EqOn (p' j) (e j).symm (e j).target)
    (hTrans : ∀ i j, ContDiffOn ℝ 1 ((a i).symm.trans (e j)) ((a i).symm.trans (e j)).source)
    (hX' : ∀ j, ContDiffOn ℝ 1 (X ∘ p' j) (e j).target)
    (slice : Measure M) (hSupport : slice.restrict (ρ' ⁻¹' {u}) = slice)
    (hArc : ∀ j, slice.restrict (e j).source =
      (volume.withDensity (fun s ↦ coareaSliceDensity (X ∘ p' j) (e j).target (u,s))).map
        (fun s ↦ p' j (u,s)))
    (hCover : ρ' ⁻¹' {u} ⊆ ⋃ j, (e j).source) [Finite (ConnectedComponents cut)]
    (g : ℝ) (hGenus : (cappedGenusDefect (Nat.card (ConnectedComponents cut))
      periods.components d.euler : ℝ) ≤ g) :
    let K (x : M) := (‖H x‖ ^ 2 - A₂ x) / 2
    let c : ℝ := Nat.card (ConnectedComponents cut)
    let b : ℝ := periods.components
    let γ : ℝ := cappedGenusDefect (Nat.card (ConnectedComponents cut)) periods.components d.euler
    Integrable kg slice ∧ Integrable κ slice ∧
    (∫ x in cut, K x ∂μ) + (∫ x, kg x ∂slice) = 2 * Real.pi * (2*c - 2*γ - b) ∧
    (2 * Real.pi * b ≤ ∫ x, κ x ∂slice) ∧
    (∀ᵐ x ∂slice, kg x ≤ κ x) ∧ 0 ≤ c ∧ γ ≤ g := by
  intro K c b γ
  have hLength := material_coarea_slice_eq_sum_closed_arclength ρ' hρ' u X e p' he hp' hInv'
    hX' slice hSupport hArc hCover periods.path periods.start periods.stop periods.continuousPath
    (fun i s ↦ show periods.path i s ∈ ρ' ⁻¹' {u} by rw [hLevel]; exact periods.level i s)
    periods.injectivePeriod periods.disjointPeriods (hLevel.symm ▸ periods.cover)
    (fun i j ↦ periods.smoothCoordinate i (e j) (fun l ↦ hTrans l j))
  have hTriangles := d.gaussBonnet hp hInv μ hμ H A₂ hHMeas hAMeas hHCont hACont hH hA
  have hClosed (i : Fin periods.components) :
      (X ∘ periods.path i) (periods.stop i) = (X ∘ periods.path i) (periods.start i) :=
    congrArg X (periods.closed i)
  have h := regular_cut_boundary_data_of_triangulation_and_periods μ slice cut K d.euler 0 g
    (Nat.cast_nonneg _) (by simpa only [Fintype.card_fin] using hGenus) X
    periods.path periods.start periods.stop periods.continuousPath periods.interval periods.smoothImage
    periods.regular hClosed periods.closedTangent hLength periods.inward periods.continuousInward
    periods.unitInward kg κ hkg hκ periods.signedCurvature periods.totalCurvature periods.edgeCount
    periods.nodes periods.increasing periods.first periods.last periods.edges d.boundary d.boundaryNormal
    periods.edgePath periods.edgeInward hTriangles
  simpa only [Fintype.card_fin] using h

end LeanGeometry.Ilmanen1995
