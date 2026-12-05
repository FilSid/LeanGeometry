module

public import LeanGeometry.Ilmanen1995.RegularBallComponentCarrierGraph
public import LeanGeometry.Ilmanen1995.RegularBallIndexedBoundaryOccurrence
public import LeanGeometry.Ilmanen1995.RegularSphereComponentPeriods

/-! # Common boundary occurrences from periods of the actual spherical level -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open Function Set Topology
open scoped ContDiff

local notation "Plane" => ℝ × ℝ
local notation "I" => unitInterval

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "L" => S.position ⁻¹' Metric.sphere y r

variable (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
  (j : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph) → ℕ)
  (hCharts : ∀ f, F.chart f = materialComplexChart (S.charts (j f)))
  (hMin : ∀ f, PlanarCrosscutChainMinimizing
    (F.chart f '' connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph)
      (F.representative f).val) (F.cuts f))
  [Finite (ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))]

local notation "κ" => ConnectedComponents ↥L

include j hCharts hMin in
/-- The actual periodic spherical components and auxiliary coordinate
circles yield one physical subdivision for all material faces. Empty
spherical level means an empty left summand in the period index. -/
public theorem exists_commonBoundaryOccurrences_with_sphereTraces
    [Finite κ] (hr : 0 ≤ r)
    (hC2 : ∀ i k, ContDiffOn ℝ 2 (D.score i ∘ S.inverse k) (S.charts k).target)
    (β : κ → ℝ → ↥L) (T : κ → ℝ)
    (hTrace : ∀ k, 0 < T k ∧ Continuous (β k) ∧ Periodic (β k) (T k) ∧
      InjOn (β k) (Ioc 0 (T k)) ∧ β k '' Ioc 0 (T k) = ConnectedComponents.mk ⁻¹' {k}) :
    let B : κ ⊕ Fin D.n → Set M := Sum.elim
      (fun k ↦ (Subtype.val ∘ β k) '' Ioc 0 (T k)) (fun i ↦ {x | D.score (some i) x = 0})
    let γ : κ ⊕ Fin D.n → ℝ → M := Sum.elim (fun k ↦ Subtype.val ∘ β k) D.coordinateCirclePeriod
    let b : κ ⊕ Fin D.n → ℝ := Sum.elim T (fun _ ↦ 1)
    ∃ (n : κ ⊕ Fin D.n → ℕ) (p : ∀ k, Fin (n k + 1) → ℝ),
      MaterialPeriodicSubdivision γ (fun _ ↦ 0) b B n p ∧
      let O := Σ k, Fin (n k)
      let α := periodicGraphEdgePath γ p
      let Γ := Sum.elim α F.path
      ∃ (m : O ⊕ F.Cut → ℕ) (q : ∀ k, Fin (m k + 1) → ℝ),
        MaterialIntervalSubdivision Γ (materialIntervalEndpointSet Γ) m q ∧
        (⋃ e : Σ k, Fin (m k), periodicGraphClosedEdge Γ q e) =
          (D.graph ∪ ⋃ d : F.Cut, F.path d '' Icc (0 : ℝ) 1) ∧
        ∀ f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph),
          ∃ (count : ℕ) (index : Fin count ≃ F.RefinedBoundaryOpenShore α q f)
            (start : Fin count → Bool) (next : Equiv.Perm (Fin count))
            (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f))),
            ∀ (i : Fin count) (t : I), (H (slitBoundaryPoint next i t)).val.project.val =
              slitDirectedEdgePath (materialSlitEdgePath Γ q) ((index i).1, start i) t := by
  intro B γ b
  let β₀ (k : κ) := Subtype.val ∘ β k
  have hImage (k : κ) : β₀ k '' Ioc 0 (T k) =
      (Subtype.val : ↥L → M) '' (ConnectedComponents.mk ⁻¹' {k}) := by
    change (Subtype.val ∘ β k) '' Ioc 0 (T k) = _
    rw [image_comp, (hTrace k).2.2.2.2]
  have hDisj : Pairwise (Disjoint on fun k ↦ β₀ k '' Ioc 0 (T k)) := by
    intro k l hkl
    change Disjoint (β₀ k '' Ioc 0 (T k)) (β₀ l '' Ioc 0 (T l))
    rw [hImage, hImage]
    apply disjoint_left.mpr
    rintro x ⟨v,hv,hvx⟩ ⟨w,hw,hwx⟩
    have h : v = w := Subtype.ext (hvx.trans hwx.symm)
    subst w
    exact hkl (hv.symm.trans hw)
  have hLevel : (⋃ k, β₀ k '' Ioc 0 (T k)) = L := by
    ext x
    constructor
    · intro hx
      obtain ⟨k,hk⟩ := mem_iUnion.mp hx
      rw [hImage] at hk
      obtain ⟨v,_,rfl⟩ := hk
      exact v.property
    · intro hx
      let v : ↥L := ⟨x,hx⟩
      refine mem_iUnion.mpr ⟨ConnectedComponents.mk v, ?_⟩
      rw [hImage]
      exact ⟨v,rfl,rfl⟩
  obtain ⟨n,p,graph,_,_,_⟩ := D.exists_componentCarrierPeriodicSubdivision hr β₀ T
    (fun k ↦ (hTrace k).1) (fun k ↦ continuous_subtype_val.comp (hTrace k).2.1)
    (fun k t ↦ congrArg Subtype.val ((hTrace k).2.2.1 t))
    (fun k _ hs _ ht h ↦ (hTrace k).2.2.2.1 hs ht (Subtype.ext h))
    hDisj hLevel (P := ∅) finite_empty
  let owner : κ ⊕ Fin D.n → Option (Fin D.n) := componentCarrierOwner D.n
  have hOwnerCover (l : Option (Fin D.n)) :
      (⋃ k : {k // owner k = l}, B k.val) = {x | D.score l x = 0} :=
    D.componentCarrierOwner_union_eq_score_zero (fun k ↦ β₀ k '' Ioc 0 (T k)) hr hLevel l
  have hOwn (k : κ ⊕ Fin D.n) : B k ⊆ {x | D.score (owner k) x = 0} := by
    rw [← hOwnerCover]
    exact subset_iUnion (fun l : {l // owner l = owner k} ↦ B l.val) ⟨k,rfl⟩
  refine ⟨n,p,graph,?_⟩
  exact D.exists_indexed_commonMaterialBoundaryOccurrences F j hCharts hMin graph owner hOwn
    (fun l ↦ (hOwnerCover l).symm.subset) hr hC2

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Function Set Topology
open scoped ContDiff

local notation "Plane" => ℝ × ℝ
local notation "I" => unitInterval

/-- A regular material ball produces the actual spherical component periods,
the auxiliary coordinate circles and the minimizing material crosscuts. All
cut-open faces use a common refinement, and their oriented boundary
occurrences project to its exact closed edge parametrizations. -/
public theorem exists_materialBoundaryOccurrences_of_regular_ball
    {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : ProperImmersedSurfaceSlice M E) (y : E) {r : ℝ} (hr : 0 ≤ r)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x - y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (S.charts j x) ≠ 0) :
    let L := S.position ⁻¹' Metric.sphere y r
    let K := ConnectedComponents ↥L
    Finite K ∧ ∃ (β : K → ℝ → ↥L) (T : K → ℝ),
      (∀ k, 0 < T k ∧ Continuous (β k) ∧ Periodic (β k) (T k) ∧
        InjOn (β k) (Ioc 0 (T k)) ∧ β k '' Ioc 0 (T k) = ConnectedComponents.mk ⁻¹' {k}) ∧
      ∃ D : RegularBallCoordinateArrangement S y r,
        (∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target) ∧
        let U := S.position ⁻¹' Metric.ball y r \ D.graph
        Finite (ConnectedComponents ↥U) ∧
        ∃ (F : MaterialFaceSlitFamily U) (idx : ConnectedComponents ↥U → Fin D.n),
          (∀ f, F.chart f = materialComplexChart (S.charts (D.chartIndex (idx f)))) ∧
          (∀ f, PlanarCrosscutChainMinimizing
            (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f)) ∧
          let B : K ⊕ Fin D.n → Set M := Sum.elim
            (fun k ↦ (Subtype.val ∘ β k) '' Ioc 0 (T k)) (fun i ↦ {x | D.score (some i) x = 0})
          let γ : K ⊕ Fin D.n → ℝ → M := Sum.elim (fun k ↦ Subtype.val ∘ β k) D.coordinateCirclePeriod
          let b : K ⊕ Fin D.n → ℝ := Sum.elim T (fun _ ↦ 1)
          ∃ (n : K ⊕ Fin D.n → ℕ) (p : ∀ k, Fin (n k + 1) → ℝ),
            MaterialPeriodicSubdivision γ (fun _ ↦ 0) b B n p ∧
            let O := Σ k, Fin (n k)
            let α := periodicGraphEdgePath γ p
            let Γ := Sum.elim α F.path
            ∃ (m : O ⊕ F.Cut → ℕ) (q : ∀ k, Fin (m k + 1) → ℝ),
              MaterialIntervalSubdivision Γ (materialIntervalEndpointSet Γ) m q ∧
              (⋃ e : Σ k, Fin (m k), periodicGraphClosedEdge Γ q e) =
                (D.graph ∪ ⋃ d : F.Cut, F.path d '' Icc (0 : ℝ) 1) ∧
              ∀ f : ConnectedComponents ↥U,
                ∃ (count : ℕ) (index : Fin count ≃ F.RefinedBoundaryOpenShore α q f)
                  (start : Fin count → Bool) (next : Equiv.Perm (Fin count))
                  (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f))),
                  ∀ (i : Fin count) (t : I), (H (slitBoundaryPoint next i t)).val.project.val =
                    slitDirectedEdgePath (materialSlitEdgePath Γ q) ((index i).1, start i) t := by
  intro L K
  obtain ⟨hK,β,T,hTrace⟩ := S.exists_periodicSphereComponentTraces y hr hReg
  obtain ⟨D,hC2⟩ := S.exists_coordinateArrangement_of_regular_ball_with_C2_scores y r hReg
  obtain ⟨hF,F,idx,hCharts,hMin⟩ := D.exists_material_slit_family_with_chart_index hr
  let _ : Finite K := hK
  let _ : Finite (ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph)) := hF
  refine ⟨hK,β,T,hTrace,D,hC2,hF,F,idx,hCharts,hMin,?_⟩
  exact D.exists_commonBoundaryOccurrences_with_sphereTraces F (D.chartIndex ∘ idx) hCharts hMin
    hr hC2 β T hTrace

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
