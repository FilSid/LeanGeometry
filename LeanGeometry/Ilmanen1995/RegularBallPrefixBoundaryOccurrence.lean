module

public import LeanGeometry.Ilmanen1995.MaterialNativeShoreReadout
public import LeanGeometry.Ilmanen1995.MaterialRetainedBoundaryAssembly
public import LeanGeometry.Ilmanen1995.RegularBallCanonicalRetainedBoundary
public import LeanGeometry.Ilmanen1995.RegularBallPrefixOriginalEndpointFibers
public import LeanGeometry.Ilmanen1995.MaterialPrefixInternalCatalogLimits

/-! # Genuine oriented occurrences at every cut prefix -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open Function Set Topology
open scoped ContDiff

local notation "Plane" => ℝ × ℝ
local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1

variable {M E J : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Finite J]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

variable {U : Set M}

variable (F : MaterialFaceSlitFamily U)
  (j : ConnectedComponents ↥U → ℕ)
  (hCharts : ∀ g, F.chart g = materialComplexChart (S.charts (j g)))
  (hMin : ∀ g, PlanarCrosscutChainMinimizing
    (F.chart g '' connectedComponentIn U
      (F.representative g).val) (F.cuts g))
  (f : ConnectedComponents ↥U) (α : J → ℝ → M)
  {marks : Set M} {n : J ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) marks n p)

local notation "Γ" => Sum.elim α F.path
local notation "B" => F.finalFace f
local notation "Shore" => F.RefinedBoundaryOpenShore α p f
local notation "Edge" => Σ i, Fin (n i)

include j hCharts hMin data in
set_option maxHeartbeats 450000 in
/-- A single normalized native final shore family simultaneously induces
the actual occurrence presentations at every cutoff. The occurrence reads
the lifted closed shores themselves as well as their material projections. -/
public theorem exists_native_prefixBoundaryOccurrences_with_shoreLift (hr : 0 ≤ r)
    (hUEq : U = S.position ⁻¹' Metric.ball y r \ D.graph)
    (hC2 : ∀ i k, ContDiffOn ℝ 2 (D.score i ∘ S.inverse k) (S.charts k).target)
    (hOld : (⋃ i, α i '' I) = D.graph) (hMarks : F.endpoints ⊆ marks)
    (hU : IsOpen U) (hOutside : ∀ i, Disjoint (α i '' I) U)
    [Finite (ConnectedComponents ↥U)]
    (C : ∀ e : Σ i : J ⊕ F.Cut, Fin (n i),
      MaterialOpenEdgeLiftCatalog (F.finalFace f)
        (fun t : ↥(Ioo (0 : ℝ) 1) ↦ periodicGraphEdgePath (Sum.elim α F.path) p e t.val)
        (F.RefinedOpenShoreLabel α p f e))
    (hSign : ∀ (slit : Fin (F.cuts f).length) (e : Fin (n (Sum.inr ⟨f,slit⟩)))
        (b : Bool) (t : I°),
      let physical : Edge := ⟨Sum.inr ⟨f,slit⟩,e⟩
      @MaterialOpenEdgeLiftCatalog.lift M _ (F.finalFace f)
        (fun t : ↥(Ioo (0 : ℝ) 1) ↦ periodicGraphEdgePath Γ p physical t.val)
        (MaterialFaceSlitFamily.RefinedOpenShoreLabel (n := n) F α p f physical)
        (C physical) ⟨some b,⟨slit,rfl⟩⟩ t =
        @MaterialFaceSlitFamily.refinedSlitOpenEdgeLift M J _ _ U marks _ F α n p data
          hU hOutside f ⟨slit,e⟩ b
          (@MaterialFaceSlitFamily.refinedSlitParameter M J _ U marks F α n p data f ⟨slit,e⟩ t))
    {k : ℕ} (index : Fin k ≃ Shore) (start : Fin k → Bool) (next : Equiv.Perm (Fin k))
    (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f)))
    (hH : ∀ (i : Fin k) (t : unitInterval), (H (slitBoundaryPoint next i t)).val.project.val =
      slitDirectedEdgePath (materialSlitEdgePath Γ p) ((index i).1,start i) t) :
    ∃ (L : Shore → unitInterval → ↥(MaterialCutOpen.boundary B))
      (hRead : ∀ s t, (L s t).val.project.val = periodicGraphEdgePath Γ p s.1 t.val),
      (∀ s, Continuous (L s)) ∧
      (∀ s (t : I°), (L s (MaterialCutOpen.openUnitParam t)).val = (C s.1).lift s.2 t) ∧
      ∀ depth : ConnectedComponents ↥U → ℕ,
        ∃ (hLocal : ∀ x : ↥(closure B), ∃ ι : Type,
          Nonempty (MaterialCenteredBankFamily (F.prefixFace f (depth f)) x.val ι))
          (P : MaterialCutOpen.RetainedBoundaryPresentation (F.prefixFace f (depth f)) B
            ((⋃ i, α i '' I) ∪ F.prefixSlitCarrier depth)),
          (∀ w, (P.map w).val = MaterialCutOpen.forgetCuts
            (F.finalFace_subset_prefixFace f (depth f)) hLocal w.val.val) ∧
          let R := F.retainedBoundaryShoreLift f depth α data P (fun s : Shore ↦ Sigma.fst s) L hRead
          ∃ (l : ℕ) (select : Fin l ≃ F.RetainedBoundaryShore depth (fun s : Shore ↦ Sigma.fst s))
            (direction : Fin l → Bool) (successor : Equiv.Perm (Fin l))
            (H₀ : SlitBoundaryOccurrence successor ≃ₜ ↥(MaterialCutOpen.boundary
              (F.prefixFace f (depth f)))),
            (∀ i t, H₀ (slitBoundaryPoint successor i t) =
              slitDirectedEdgePath R (select i,direction i) t) ∧
            ∀ (i : Fin l) (t : unitInterval), (H₀ (slitBoundaryPoint successor i t)).val.project.val =
              @slitDirectedEdgePath M Edge (materialSlitEdgePath Γ p)
                (Sigma.fst (Subtype.val (select i)),direction i) t := by
  subst U
  let U₀ := S.position ⁻¹' Metric.ball y r \ D.graph
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  let edge : (F.RefinedBoundaryOpenShore α p f) → (Σ i : J ⊕ F.Cut, Fin (n i)) := Sigma.fst
  obtain ⟨L,hL,hRead,hNative,hOpen,hFull⟩ :=
    F.exists_finalClosedShoreLift_with_native_catalog f α data C index start next H hH
  refine ⟨L,hRead,hL,hNative,?_⟩
  intro depth
  let A := F.prefixFace f (depth f)
  let V₀ := periodicGraphVertices (F.prefixArcs depth α)
    (fun i ↦ p ((F.prefixArcEmbedding depth) i))
  obtain ⟨hLocal,P,hCanonical⟩ := D.exists_prefixBoundary_canonicalRetainedFinal hr hC2
    F j hCharts hMin f depth α data hOld
  let R := F.retainedBoundaryShoreLift f depth α data P edge L hRead
  have hB : IsOpen A := F.isOpen_prefixFace f hU (depth f)
  have hBanks (x : ↥(closure A)) : ∃ ι : Type, Nonempty (MaterialCenteredBankFamily A x.val ι) := by
    obtain ⟨ι,_,h⟩ := D.exists_centered_prefixFace_banks F j hCharts hMin hr hC2 f
      (depth f) (x := x.val) x.property
    exact ⟨ι,h⟩
  have hCorner (z : ↥(MaterialCutOpen.boundary A)) (hz : z.val.project.val ∈ V₀) :
      Nonempty (Bool ≃ {u : (F.RetainedBoundaryShore depth edge) × Bool // materialShoreEndpointAt R u = z}) := by
    have hVertex : z.val.project.val ∈ periodicGraphVertices (Sum.elim α F.path) p := by
      have hVEq := F.prefix_vertices_eq depth α data
      change z.val.project.val ∈ V₀ at hz
      rw [show V₀ = _ from hVEq] at hz
      exact hz.1
    by_cases hx : z.val.project.val ∈ D.graph
    · exact D.exists_native_retained_originalVertex_endpoint_equiv F j hCharts hMin f depth α data
        hr hC2 P L hRead hFull z hx hVertex
    · have hFine : z.val.project.val ∈ frontier (F.finalFace f) :=
        F.frontier_prefixFace_subset_final f (depth f) hU.connectedComponentIn z.property
      rcases D.frontier_finalFace_cases hr F f hFine with h | h
      · exact (hx h.2).elim
      · have hInternal : z.val.project.val ∈ U₀ := connectedComponentIn_subset _ _ h.1
        have hNative' (d : Σ k : Fin (F.cuts f).length, Fin (n (Sum.inr ⟨f,k⟩))) (b : Bool) (t : I°) :
            (L ⟨(⟨Sum.inr ⟨f,d.1⟩,d.2⟩ : Σ i : J ⊕ F.Cut, Fin (n i)),⟨some b,⟨d.1,rfl⟩⟩⟩
              (MaterialCutOpen.openUnitParam t)).val =
              @MaterialFaceSlitFamily.refinedSlitOpenEdgeLift M J _ _ U₀ marks _ F α n p data
                hU hOutside f d b
                (@MaterialFaceSlitFamily.refinedSlitParameter M J _ U₀ marks F α n p data f d t) :=
          (hNative _ t).trans (hSign d.1 d.2 b t)
        exact F.exists_retainedInternalCatalog_endpoint_equiv α data f depth
          hU hOutside L P hRead hNative' hLocal hCanonical hL hB hMarks z hInternal hVertex
  obtain ⟨l,select,direction,successor,J,hActual,hJ⟩ := F.exists_retainedBoundaryOccurrence_of_vertex_fibers
    f depth α data P edge L hRead hL hBanks hOpen hCorner
  exact ⟨hLocal,P,hCanonical,l,select,direction,successor,J,hActual,hJ⟩

include j hCharts hMin data in
set_option maxHeartbeats 400000 in
/-- On the common physical subdivision, every prefix has a true finite
oriented occurrence homeomorphism. Its labels are exactly the retained
full shores. Its directional readout holds on closed intervals. -/
public theorem exists_native_prefixBoundaryOccurrence (hr : 0 ≤ r)
    (hUEq : U = S.position ⁻¹' Metric.ball y r \ D.graph)
    (hC2 : ∀ i k, ContDiffOn ℝ 2 (D.score i ∘ S.inverse k) (S.charts k).target)
    (hOld : (⋃ i, α i '' I) = D.graph) (hMarks : F.endpoints ⊆ marks)
    (hU : IsOpen U) (hOutside : ∀ i, Disjoint (α i '' I) U)
    [Finite (ConnectedComponents ↥U)]
    (C : ∀ e : Σ i : J ⊕ F.Cut, Fin (n i),
      MaterialOpenEdgeLiftCatalog (F.finalFace f)
        (fun t : ↥(Ioo (0 : ℝ) 1) ↦ periodicGraphEdgePath (Sum.elim α F.path) p e t.val)
        (F.RefinedOpenShoreLabel α p f e))
    (hSign : ∀ (slit : Fin (F.cuts f).length) (e : Fin (n (Sum.inr ⟨f,slit⟩)))
        (b : Bool) (t : I°),
      let physical : Edge := ⟨Sum.inr ⟨f,slit⟩,e⟩
      @MaterialOpenEdgeLiftCatalog.lift M _ (F.finalFace f)
        (fun t : ↥(Ioo (0 : ℝ) 1) ↦ periodicGraphEdgePath Γ p physical t.val)
        (MaterialFaceSlitFamily.RefinedOpenShoreLabel (n := n) F α p f physical)
        (C physical) ⟨some b,⟨slit,rfl⟩⟩ t =
        @MaterialFaceSlitFamily.refinedSlitOpenEdgeLift M J _ _ U marks _ F α n p data
          hU hOutside f ⟨slit,e⟩ b
          (@MaterialFaceSlitFamily.refinedSlitParameter M J _ U marks F α n p data f ⟨slit,e⟩ t))
    {k : ℕ} (index : Fin k ≃ Shore) (start : Fin k → Bool) (next : Equiv.Perm (Fin k))
    (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f)))
    (hH : ∀ (i : Fin k) (t : unitInterval), (H (slitBoundaryPoint next i t)).val.project.val =
      slitDirectedEdgePath (materialSlitEdgePath Γ p) ((index i).1,start i) t)
    (depth : ConnectedComponents ↥U → ℕ) :
    ∃ (l : ℕ) (select : Fin l ≃ F.RetainedBoundaryShore depth
        (fun s : F.RefinedBoundaryOpenShore α p f ↦ Sigma.fst s))
      (direction : Fin l → Bool) (successor : Equiv.Perm (Fin l))
      (H₀ : SlitBoundaryOccurrence successor ≃ₜ ↥(MaterialCutOpen.boundary (F.prefixFace f (depth f)))),
      ∀ (i : Fin l) (t : unitInterval), (H₀ (slitBoundaryPoint successor i t)).val.project.val =
        @slitDirectedEdgePath M Edge (materialSlitEdgePath Γ p)
          (Sigma.fst (Subtype.val (select i)),direction i) t := by

  obtain ⟨_,_,_,_,hPrefixes⟩ := D.exists_native_prefixBoundaryOccurrences_with_shoreLift
    F j hCharts hMin f α data hr hUEq hC2 hOld hMarks hU hOutside C hSign index start next H hH
  obtain ⟨_,_,_,l,select,direction,successor,H₀,_,hPhysical⟩ := hPrefixes depth
  exact ⟨l,select,direction,successor,H₀,hPhysical⟩

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
