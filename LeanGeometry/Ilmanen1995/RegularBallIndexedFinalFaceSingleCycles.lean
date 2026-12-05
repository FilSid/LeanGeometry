module

public import LeanGeometry.Ilmanen1995.RegularBallIndexedBoundaryOccurrence
public import LeanGeometry.Ilmanen1995.RegularBallFinalFaceSingleCycle
import all LeanGeometry.Ilmanen1995.RegularBallIndexedBoundaryOccurrence

/-! # A single final cycle on the common physical subdivision -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open Function Set Topology
open scoped ContDiff

local notation "Plane" => ℝ × ℝ
local notation "I" => unitInterval

variable {M E ι : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Finite ι]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

variable (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
  (j : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph) → ℕ)
  (hCharts : ∀ g, F.chart g = materialComplexChart (S.charts (j g)))
  (hMin : ∀ g, PlanarCrosscutChainMinimizing
    (F.chart g '' connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph)
      (F.representative g).val) (F.cuts g))
  {γ : ι → ℝ → M} {a b : ι → ℝ} {G : ι → Set M} {n : ι → ℕ}
  {p : ∀ i : ι, Fin (n i+1) → ℝ}
  (graph : MaterialPeriodicSubdivision γ a b G n p)
  (owner : ι → Option (Fin D.n))
  (hOwner : ∀ i, G i ⊆ {x | D.score (owner i) x = 0})
  (hScoreCover : ∀ l, {x | D.score l x = 0} ⊆ ⋃ i : {i : ι // owner i = l}, G i.val)

local notation "O" => Σ i : ι, Fin (n i)
local notation "α" => periodicGraphEdgePath γ p
local notation "Γ" => Sum.elim α F.path

include j hCharts hMin graph owner hOwner hScoreCover in
set_option maxHeartbeats 1200000 in
/-- From the actual indexed material graph and minimizing cuts, construct
the final occurrence of every cut-open face on one common subdivision.
Every such occurrence consists of a single cycle. -/
public theorem exists_indexed_common_finalFaceSingleCycles (hr : 0 ≤ r)
    (hC2 : ∀ l k, ContDiffOn ℝ 2 (D.score l ∘ S.inverse k) (S.charts k).target) :
    ∃ (m : O ⊕ F.Cut → ℕ) (q : ∀ i, Fin (m i+1) → ℝ),
      MaterialIntervalSubdivision Γ (materialIntervalEndpointSet Γ) m q ∧
      (⋃ e : Σ i, Fin (m i), periodicGraphClosedEdge Γ q e) =
        (D.graph ∪ ⋃ d : F.Cut, F.path d '' Icc (0 : ℝ) 1) ∧
      ∀ f : ConnectedComponents ↥U,
        ∃ (k : ℕ) (index : Fin k ≃ F.RefinedBoundaryOpenShore α q f)
          (start : Fin k → Bool) (next : Equiv.Perm (Fin k))
          (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f))),
          (∀ i t, (H (slitBoundaryPoint next i t)).val.project.val =
            slitDirectedEdgePath (materialSlitEdgePath Γ q) ((index i).1,start i) t) ∧
          Nat.card (EdgeSideOrbit next) = 1 := by
  let : Finite (ConnectedComponents ↥U) := D.finite_material_faces hr
  obtain ⟨m,q,data,hCarrier,hFine⟩ := D.exists_indexed_commonMaterialBoundaryOccurrences F j hCharts hMin
    graph owner hOwner hScoreCover hr hC2
  refine ⟨m,q,data,hCarrier,?_⟩
  intro f
  have hAll : (⋃ i, G i) = D.graph := D.indexed_original_carriers_eq_graph owner hOwner hScoreCover
  have hOld : (⋃ i : O, α i '' Icc (0 : ℝ) 1) = D.graph :=
    (original_normalized_paths_eq_carriers graph).trans hAll
  obtain ⟨hOpen,hOutside,C,hSign,_⟩ := D.exists_indexed_materialBoundaryOpenEdgeCatalog F f (j f)
    (hCharts f) (hMin f) graph owner hOwner hScoreCover data hr hC2
  obtain ⟨k,index,start,next,H,hH⟩ := hFine f
  have hCard := D.finalFace_occurrence_has_one_cycle_of_native_catalog F j hCharts hMin f α data
    hr rfl hC2 hOld hOpen hOutside C hSign index start next H hH
  exact ⟨k,index,start,next,H,hH,hCard⟩

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
