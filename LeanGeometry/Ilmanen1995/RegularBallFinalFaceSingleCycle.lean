module

public import LeanGeometry.Ilmanen1995.RegularBallPrefixBoundaryOccurrence
public import LeanGeometry.Ilmanen1995.RegularBallActualRefinedSplice
public import LeanGeometry.Ilmanen1995.RegularBallActualCutChartStep
public import LeanGeometry.Ilmanen1995.ActualRefinedSpliceComplement
public import LeanGeometry.Ilmanen1995.BoundaryComplementLabelsInvariant
import all LeanGeometry.Ilmanen1995.RegularBallZeroPrefixComplementCycles

/-! # The final actual cut-open face has one boundary cycle -/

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
  {n : J ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) (materialIntervalEndpointSet (Sum.elim α F.path)) n p)

local notation "Γ" => Sum.elim α F.path
local notation "B" => F.finalFace f
local notation "Shore" => F.RefinedBoundaryOpenShore α p f
local notation "Edge" => Σ i, Fin (n i)

include j hCharts hMin data in
set_option maxHeartbeats 1400000 in
/-- Every occurrence of the final cut-open face has one cycle. The
proof starts from the actual zero-prefix complement bijection and passes
through the actual refined splice at each cut. -/
public theorem finalFace_occurrence_has_one_cycle_of_native_catalog (hr : 0 ≤ r)
    (hUEq : U = S.position ⁻¹' Metric.ball y r \ D.graph)
    (hC2 : ∀ i k, ContDiffOn ℝ 2 (D.score i ∘ S.inverse k) (S.charts k).target)
    (hOld : (⋃ i, α i '' I) = D.graph)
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
        @MaterialFaceSlitFamily.refinedSlitOpenEdgeLift M J _ _ U (materialIntervalEndpointSet (Sum.elim α F.path)) _ F α n p data
          hU hOutside f ⟨slit,e⟩ b
          (@MaterialFaceSlitFamily.refinedSlitParameter M J _ U (materialIntervalEndpointSet (Sum.elim α F.path)) F α n p data f ⟨slit,e⟩ t))
    {k : ℕ} (index : Fin k ≃ Shore) (start : Fin k → Bool) (next : Equiv.Perm (Fin k))
    (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f)))
    (hH : ∀ (i : Fin k) (t : unitInterval), (H (slitBoundaryPoint next i t)).val.project.val =
      slitDirectedEdgePath (materialSlitEdgePath Γ p) ((index i).1,start i) t) :
    Nat.card (EdgeSideOrbit next) = 1 := by
  subst U
  let U₀ := S.position ⁻¹' Metric.ball y r \ D.graph
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  let chart := F.chart f
  have hC : IsOpen (connectedComponentIn U₀ (F.representative f).val) := hU.connectedComponentIn
  have hMarks : F.endpoints ⊆ materialIntervalEndpointSet (Sum.elim α F.path) := by
    rintro _ ⟨⟨c,b⟩,rfl⟩
    cases b
    · exact Or.inl ⟨Sum.inr c,rfl⟩
    · exact Or.inr ⟨Sum.inr c,rfl⟩
  obtain ⟨L,hRead,hL,hNative,hPrefixes⟩ := D.exists_native_prefixBoundaryOccurrences_with_shoreLift
    F j hCharts hMin f α data hr rfl hC2 hOld hMarks hU hOutside C hSign index start next H hH
  let good (d : ℕ) : Prop :=
    ∀ (hA : IsOpen (F.prefixFace f d)) (hS : closure (F.prefixFace f d) ⊆ chart.source)
      (hK : IsCompact (closure (F.prefixFace f d))) {m : ℕ}
      (q : Equiv.Perm (Fin m)) (J : SlitBoundaryOccurrence q ≃ₜ ↥(MaterialCutOpen.boundary (F.prefixFace f d))),
      Bijective (slitBoundaryCycleComplementComponent chart hA hS hK q J)
  have hZero : good 0 := by
    unfold good
    rw [F.prefixFace_zero f]
    intro hA hS hK m q J
    obtain ⟨ρ,hBij,hTrace⟩ := D.exists_zeroPrefix_cycle_complement_bijection hr
      (F.representative f).property chart hS q J
    have hEq : slitBoundaryCycleComplementComponent chart hA hS hK q J = ρ := by
      funext u
      obtain ⟨d,rfl⟩ := Quotient.exists_rep u
      obtain ⟨w,hw,hρ,_⟩ := hTrace (slitBoundaryCorner q d)
      exact (congrArg ConnectedComponents.mk (Subtype.ext hw.symm)).trans hρ.symm
    rwa [hEq]
  have hInd (d : ℕ) (hd : d ≤ (F.cuts f).length) : good d := by
    induction d with
    | zero => exact hZero
    | succ d ih =>
      let cut : Fin (F.cuts f).length := ⟨d, hd⟩
      obtain ⟨h₀,P₀,hCan₀,m₀,i₀,s₀,p₀,J₀,hJ₀,_⟩ := hPrefixes (fun _ ↦ d)
      obtain ⟨h₁,P₁,hCan₁,m₁,i₁,s₁,p₁,J₁,hJ₁,_⟩ := hPrefixes (fun _ ↦ d+1)
      obtain ⟨q,a,b,positive,labels,Q₀,Q₁,_,ha,hb,_,hKeep,_⟩ :=
        D.exists_actual_refinedSplice_at_cut F j hCharts hMin f α data cut hr rfl hC2 hOld
          hU hOutside C L hRead hL hNative hSign P₀ P₁ h₀ h₁ hCan₀ hCan₁
          i₀ i₁ s₀ s₁ p₀ p₁ J₀ J₁ hJ₀ hJ₁
      obtain ⟨hCut,hChart,hFinite,hOpen₀,hS₀,hK₀,hOpen₁,hS₁,hK₁⟩ := D.actual_cut_chart_step hr F f cut
      let _ := hFinite
      have ht₀ : chart (Q₀ (slitBoundaryCorner q a)).val.project.val = chart (F.path ⟨f,cut⟩ 0) :=
        congrArg chart ha
      have ht₁ : chart (Q₀ (slitBoundaryCorner q b)).val.project.val = chart (F.path ⟨f,cut⟩ 1) :=
        congrArg chart hb
      have hCut' : ProperPlanarCrosscut (chart '' F.prefixFace f d)
          (chart (Q₀ (slitBoundaryCorner q a)).val.project.val)
          (chart (Q₀ (slitBoundaryCorner q b)).val.project.val) := by
        rw [ht₀,ht₁]
        exact hCut
      have hChart' : chart '' F.prefixFace f (d+1) = chart '' F.prefixFace f d \ segment ℝ
          (chart (Q₀ (slitBoundaryCorner q a)).val.project.val)
          (chart (Q₀ (slitBoundaryCorner q b)).val.project.val) := by
        rw [ht₀,ht₁]
        exact hChart
      have hGood := hCut'.refinedSplice_complementComponent_bijective chart hOpen₀ hS₀ hK₀
        hOpen₁ hS₁ hK₁ q Q₀ a b hChart' _ positive labels Q₁ hKeep
        (ih (Nat.le_of_succ_le hd) hOpen₀ hS₀ hK₀ q Q₀)
      intro hOpen hS hK m p' H'
      exact (boundaryCycleComplementComponent_bijective_iff chart hOpen hS hK
        _ p' Q₁ H').mp hGood
  let depth := (F.cuts f).length
  have hEnd : F.prefixFace f depth = F.finalFace f := F.prefixFace_length f
  have hGood := hInd depth le_rfl
  have hOpen : IsOpen (F.finalFace f) := hEnd ▸ (F.isOpen_prefixFace f hU depth)
  have hS : closure (F.finalFace f) ⊆ chart.source := (closure_mono sdiff_subset).trans (F.closure_source f)
  have hK : IsCompact (closure (F.finalFace f)) := D.isCompact_closure_finalFace F f
  have hπ : Bijective (slitBoundaryCycleComplementComponent chart hOpen hS hK next H) := by
    unfold good at hGood
    rw [hEnd] at hGood
    exact hGood hOpen hS hK next H
  have hCard := Nat.card_eq_of_bijective
    (slitBoundaryCycleComplementComponent chart hOpen hS hK next H) hπ
  have hCount := ((D.complement_components_at_cut_prefix hr F f).2 depth le_rfl).2
  change Nat.card (ConnectedComponents ↥(planarCrosscutDomain
    (F.chart f '' connectedComponentIn U₀ (F.representative f).val)
    ((F.cuts f).take (F.cuts f).length))ᶜ) + (F.cuts f).length = (F.cuts f).length + 1 at hCount
  rw [List.take_length, ← F.chart_image_finalFace f] at hCount
  change Nat.card (EdgeSideOrbit next) =
    Nat.card (ConnectedComponents ↥(F.chart f '' F.finalFace f)ᶜ) at hCard
  omega

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
