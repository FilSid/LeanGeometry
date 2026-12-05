module

public import LeanGeometry.Ilmanen1995.RegularBallSphereBoundaryOccurrence
public import LeanGeometry.Ilmanen1995.RegularSpherePiecewisePeriods
public import LeanGeometry.Ilmanen1995.PhaseMarkedDoubleRefinement
public import LeanGeometry.Ilmanen1995.RegularBallIndexedFinalFaceSingleCycles
public import LeanGeometry.Ilmanen1995.RegularCommonCoordinateEdgePieces

/-! # Actual regular sphere phases on the common mixed subdivision -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open AffineMap Filter Function Set Topology
open scoped ContDiff

local notation "Plane" => ℝ × ℝ
local notation "I" => unitInterval
local notation "I₀" => Icc (0 : ℝ) 1

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ} (D : RegularBallCoordinateArrangement S y r)

local notation "L" => S.position ⁻¹' Metric.sphere y r

variable (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
  (β : (ConnectedComponents ↥(S.position ⁻¹' Metric.sphere y r)) → ℝ → ↥(S.position ⁻¹' Metric.sphere y r)) (N : (ConnectedComponents ↥(S.position ⁻¹' Metric.sphere y r)) → ℕ)

set_option quotPrecheck false in
local notation "β₀" => (fun k : (ConnectedComponents ↥(S.position ⁻¹' Metric.sphere y r)) ↦ (Subtype.val : ↥(S.position ⁻¹' Metric.sphere y r) → M) ∘ β k)
set_option quotPrecheck false in
local notation "Θ" => (ConnectedComponents ↥(S.position ⁻¹' Metric.sphere y r)) ⊕ Fin D.n
local notation "γ" => Sum.elim β₀ D.coordinateCirclePeriod

omit [T2Space M] [FiniteDimensional ℝ E] in
set_option maxHeartbeats 650000 in
set_option Elab.async false in
/-- If the native sphere seams are marked in the original periodic
subdivision, every actual refined sphere edge has a C² regular extension
in the material charts containing its physical points, including its two
closed endpoints. Its normalized parameter is preserved literally. -/
public theorem exists_nativeExtension_of_phaseMarked_refined_sphere_edge
    (hTrace : ∀ k, 0 < N k ∧ Continuous (β k) ∧ Periodic (β k) (N k : ℝ) ∧
      InjOn (β k) (Ioc 0 (N k : ℝ)) ∧ β k '' Ioc 0 (N k : ℝ) = ConnectedComponents.mk ⁻¹' {k})
    (hPieces : ∀ (k : (ConnectedComponents ↥(S.position ⁻¹' Metric.sphere y r))) (i : Fin (N k)), ∃ η : ℝ → ↥(S.position ⁻¹' Metric.sphere y r),
      (∀ t ∈ I₀, β k ((i.val : ℝ) + t) = η t) ∧
      ∀ j t, t ∈ I₀ → (η t).val ∈ (S.charts j).source →
        ContDiffAt ℝ 2 (fun u ↦ materialComplexChart (S.charts j) (η u).val) t ∧
        deriv (fun u ↦ materialComplexChart (S.charts j) (η u).val) t ≠ 0)
    {n : Θ → ℕ} {p : ∀ k, Fin (n k+1) → ℝ}
    (graph : MaterialPeriodicSubdivision γ (fun _ ↦ 0) (Sum.elim (fun k ↦ (N k : ℝ)) (fun _ ↦ 1))
      (Sum.elim (fun k ↦ β₀ k '' Ioc 0 (N k : ℝ)) (fun i ↦ {x | D.score (some i) x = 0})) n p)
    (hMark : ∀ (k : (ConnectedComponents ↥(S.position ⁻¹' Metric.sphere y r))) (i : Fin (N k)), (β k (i.val : ℝ)).val ∈ range (β₀ k ∘ p (Sum.inl k)))
    {m : (Σ k, Fin (n k)) ⊕ F.Cut → ℕ} {q : ∀ d, Fin (m d+1) → ℝ}
    (data : MaterialIntervalSubdivision (Sum.elim (periodicGraphEdgePath γ p) F.path)
      (materialIntervalEndpointSet (Sum.elim (periodicGraphEdgePath γ p) F.path)) m q)
    (k : (ConnectedComponents ↥(S.position ⁻¹' Metric.sphere y r))) (d : Fin (n (Sum.inl k))) (l : Fin (m (Sum.inl ⟨Sum.inl k,d⟩))) :
    let arc : (Σ k, Fin (n k)) ⊕ F.Cut := Sum.inl ⟨Sum.inl k,d⟩
    let Γ := Sum.elim (periodicGraphEdgePath γ p) F.path
    ∃ η : ℝ → M, EqOn η (periodicGraphEdgePath Γ q ⟨arc,l⟩) I₀ ∧
      ∀ j t, t ∈ I₀ → η t ∈ (S.charts j).source →
        ContDiffAt ℝ 2 (materialComplexChart (S.charts j) ∘ η) t ∧
        deriv (materialComplexChart (S.charts j) ∘ η) t ≠ 0 := by
  intro arc Γ
  let u := q arc l.castSucc
  let v := q arc l.succ
  have hPer : Periodic (β₀ k) (N k : ℝ) := fun t ↦ congrArg Subtype.val ((hTrace k).2.2.1 t)
  have hInj : InjOn (β₀ k) (Ioc 0 (N k : ℝ)) := fun _ hs _ ht he ↦
    (hTrace k).2.2.2.1 hs ht (Subtype.ext he)
  have hOrd := data.ordered arc
  have huv : u < v := hOrd.2.1 Fin.castSucc_lt_succ
  have hu : 0 ≤ u := hOrd.2.2.1 ▸ hOrd.2.1.monotone (Fin.zero_le l.castSucc)
  have hv : v ≤ 1 := hOrd.2.2.2 ▸ hOrd.2.1.monotone (Fin.le_last l.succ)
  exact exists_regular_extension_of_phaseMarked_double_subinterval (β₀ k) hPer hInj
    (p (Sum.inl k)) (graph.increasing (Sum.inl k)) (graph.first (Sum.inl k)) (graph.last (Sum.inl k))
    (hMark k) d hu huv hv (fun j ↦ materialComplexChart (S.charts j)) (fun j ↦ (S.charts j).source)
    (fun i ↦ by
      obtain ⟨η,hη,hReg⟩ := hPieces k i
      exact ⟨Subtype.val ∘ η,fun t ht ↦ congrArg Subtype.val (hη t ht),hReg⟩)

set_option maxHeartbeats 1300000 in
set_option Elab.async false in
/-- Insert every actual native sphere phase seam in the common original
periodic subdivision before building the refined mixed cut graph. Each
sphere shore uses the resulting genuine closed regular phase, with the
same subdivision and parameter as the actual boundary occurrences. -/
public theorem exists_commonBoundaryOccurrences_with_phaseMarked_sphereTraces
    [Finite (ConnectedComponents ↥(S.position ⁻¹' Metric.sphere y r))] [Finite (ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))]
    (j : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph) → ℕ)
    (hCharts : ∀ f, F.chart f = materialComplexChart (S.charts (j f)))
    (hMin : ∀ f, PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph)
        (F.representative f).val) (F.cuts f))
    (hr : 0 ≤ r)
    (hC2 : ∀ i k, ContDiffOn ℝ 2 (D.score i ∘ S.inverse k) (S.charts k).target)
    (hTrace : ∀ k, 0 < N k ∧ Continuous (β k) ∧ Periodic (β k) (N k : ℝ) ∧
      InjOn (β k) (Ioc 0 (N k : ℝ)) ∧ β k '' Ioc 0 (N k : ℝ) = ConnectedComponents.mk ⁻¹' {k})
    (hPieces : ∀ (k : (ConnectedComponents ↥(S.position ⁻¹' Metric.sphere y r))) (i : Fin (N k)), ∃ η : ℝ → ↥(S.position ⁻¹' Metric.sphere y r),
      (∀ t ∈ I₀, β k ((i.val : ℝ) + t) = η t) ∧
      ∀ j t, t ∈ I₀ → (η t).val ∈ (S.charts j).source →
        ContDiffAt ℝ 2 (fun u ↦ materialComplexChart (S.charts j) (η u).val) t ∧
        deriv (fun u ↦ materialComplexChart (S.charts j) (η u).val) t ≠ 0) :
    let B : Θ → Set M := Sum.elim (fun k ↦ β₀ k '' Ioc 0 (N k : ℝ)) (fun i ↦ {x | D.score (some i) x = 0})
    let b : Θ → ℝ := Sum.elim (fun k ↦ (N k : ℝ)) (fun _ ↦ 1)
    ∃ (n : Θ → ℕ) (p : ∀ k, Fin (n k + 1) → ℝ),
      MaterialPeriodicSubdivision γ (fun _ ↦ 0) b B n p ∧
      let O := Σ k, Fin (n k)
      let α := periodicGraphEdgePath γ p
      let Γ := Sum.elim α F.path
      ∃ (m : O ⊕ F.Cut → ℕ) (q : ∀ k, Fin (m k + 1) → ℝ),
        MaterialIntervalSubdivision Γ (materialIntervalEndpointSet Γ) m q ∧
        (⋃ e : Σ k, Fin (m k), periodicGraphClosedEdge Γ q e) =
          (D.graph ∪ ⋃ d : F.Cut, F.path d '' I₀) ∧
        ∀ f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph),
          ∃ (count : ℕ) (index : Fin count ≃ F.RefinedBoundaryOpenShore α q f)
            (start : Fin count → Bool) (next : Equiv.Perm (Fin count))
            (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f))),
            (∀ (i : Fin count) (t : I), (H (slitBoundaryPoint next i t)).val.project.val =
              slitDirectedEdgePath (materialSlitEdgePath Γ q) ((index i).1,start i) t) ∧
            Nat.card (EdgeSideOrbit next) = 1 ∧
            ∀ i : Fin count, ∃ g : ℝ → ℂ,
              (∀ t : I, g t.val = F.chart f (H (slitBoundaryPoint next i t)).val.project.val) ∧
              ∀ t ∈ I₀, ContDiffAt ℝ 2 g t ∧ deriv g t ≠ 0 := by
  intro B b
  have hImage (k : (ConnectedComponents ↥(S.position ⁻¹' Metric.sphere y r))) : β₀ k '' Ioc 0 (N k : ℝ) =
      (Subtype.val : ↥(S.position ⁻¹' Metric.sphere y r) → M) '' (ConnectedComponents.mk ⁻¹' {k}) := by
    change (Subtype.val ∘ β k) '' Ioc 0 (N k : ℝ) = _
    rw [image_comp,(hTrace k).2.2.2.2]
  have hDisj : Pairwise (Disjoint on fun k ↦ β₀ k '' Ioc 0 (N k : ℝ)) := by
    intro k l hkl
    change Disjoint (β₀ k '' Ioc 0 (N k : ℝ)) (β₀ l '' Ioc 0 (N l : ℝ))
    rw [hImage,hImage]
    apply disjoint_left.mpr
    rintro x ⟨v,hv,hvx⟩ ⟨w,hw,hwx⟩
    have h : v = w := Subtype.ext (hvx.trans hwx.symm)
    subst w
    exact hkl (hv.symm.trans hw)
  have hLevel : (⋃ k, β₀ k '' Ioc 0 (N k : ℝ)) = L := by
    ext x
    constructor
    · intro hx
      obtain ⟨k,hk⟩ := mem_iUnion.mp hx
      rw [hImage] at hk
      obtain ⟨v,_,rfl⟩ := hk
      exact v.property
    · intro hx
      let v : ↥(S.position ⁻¹' Metric.sphere y r) := ⟨x,hx⟩
      refine mem_iUnion.mpr ⟨ConnectedComponents.mk v,?_⟩
      rw [hImage]
      exact ⟨v,rfl,rfl⟩
  let P : Set M := range (fun e : Σ k : (ConnectedComponents ↥(S.position ⁻¹' Metric.sphere y r)), Fin (N k) ↦ (β e.1 (e.2.val : ℝ)).val)
  have hP : P.Finite := finite_range _
  obtain ⟨n,p,graph,_,hMark,_⟩ := D.exists_componentCarrierPeriodicSubdivision hr β₀
    (fun k ↦ (N k : ℝ)) (fun k ↦ by exact_mod_cast (hTrace k).1)
    (fun k ↦ continuous_subtype_val.comp (hTrace k).2.1)
    (fun k t ↦ congrArg Subtype.val ((hTrace k).2.2.1 t))
    (fun k _ hs _ ht h ↦ (hTrace k).2.2.2.1 hs ht (Subtype.ext h)) hDisj hLevel hP
  have hMarks (k : (ConnectedComponents ↥(S.position ⁻¹' Metric.sphere y r))) (i : Fin (N k)) : (β k (i.val : ℝ)).val ∈ range (β₀ k ∘ p (Sum.inl k)) := by
    apply hMark (Sum.inl k)
    refine ⟨⟨⟨k,i⟩,rfl⟩,?_⟩
    change β₀ k (i.val : ℝ) ∈ β₀ k '' Ioc 0 (N k : ℝ)
    rw [periodic_image_Ioc_eq_range (by exact_mod_cast (hTrace k).1)
      (fun t ↦ congrArg Subtype.val ((hTrace k).2.2.1 t))]
    exact mem_range_self _
  let owner : Θ → Option (Fin D.n) := componentCarrierOwner D.n
  have hOwnerCover (l : Option (Fin D.n)) :
      (⋃ k : {k // owner k = l}, B k.val) = {x | D.score l x = 0} :=
    D.componentCarrierOwner_union_eq_score_zero (fun k ↦ β₀ k '' Ioc 0 (N k : ℝ)) hr hLevel l
  have hOwn (k : Θ) : B k ⊆ {x | D.score (owner k) x = 0} := by
    rw [← hOwnerCover]
    exact subset_iUnion (fun l : {l // owner l = owner k} ↦ B l.val) ⟨k,rfl⟩
  obtain ⟨m,q,data,hCarrier,hFaces⟩ := D.exists_indexed_common_finalFaceSingleCycles
    F j hCharts hMin graph owner hOwn (fun l ↦ (hOwnerCover l).symm.subset) hr hC2
  refine ⟨n,p,graph,m,q,data,hCarrier,?_⟩
  intro f
  obtain ⟨count,index,start,next,H,hRead,hOne⟩ := hFaces f
  refine ⟨count,index,start,next,H,hRead,hOne,?_⟩
  intro i
  let α := periodicGraphEdgePath γ p
  let Γ := Sum.elim α F.path
  let s := index i
  have hClosed (t : I) : periodicGraphEdgePath Γ q s.1 t.val ∈ (F.chart f).source := by
    let u := if start i then unitInterval.symm t else t
    have hImage : (H (slitBoundaryPoint next i u)).val.project.val =
        periodicGraphEdgePath Γ q s.1 t.val := by
      have h := hRead i u
      cases hDir : start i <;>
        simpa [s,slitDirectedEdgePath,materialSlitEdgePath,u,hDir,unitInterval.symm_symm] using h
    rw [← hImage]
    apply F.closure_source f
    exact closure_mono (show F.finalFace f ⊆ connectedComponentIn
      (S.position ⁻¹' Metric.ball y r \ D.graph) (F.representative f).val from sdiff_subset)
      (H (slitBoundaryPoint next i u)).val.project.property
  have hExt : ∃ η : ℝ → M, EqOn η (periodicGraphEdgePath Γ q s.1) I₀ ∧
      ∀ t ∈ I₀, ContDiffAt ℝ 2 (F.chart f ∘ η) t ∧ deriv (F.chart f ∘ η) t ≠ 0 := by
    have hClosed' (t : ℝ) (ht : t ∈ I₀) :
        periodicGraphEdgePath Γ q s.1 t ∈ (F.chart f).source := hClosed ⟨t,ht⟩
    clear hClosed
    rcases s with ⟨⟨d,l⟩,label⟩
    rcases d with (⟨k,d⟩ | ⟨f',k⟩)
    · rcases k with k | k
      · obtain ⟨η,hη,hReg⟩ := D.exists_nativeExtension_of_phaseMarked_refined_sphere_edge
          F β N hTrace hPieces graph hMarks data k d l
        refine ⟨η,hη,fun t ht ↦ ?_⟩
        rw [hCharts f]
        have ht' := hClosed' t ht
        rw [← hη ht,hCharts f,materialComplexChart_source] at ht'
        exact hReg (j f) t ht ht'
      · refine ⟨_,fun _ _ ↦ rfl,fun t ht ↦ ?_⟩
        rw [hCharts f]
        have ht' := hClosed' t ht
        rw [hCharts f,materialComplexChart_source] at ht'
        exact D.commonRefined_coordinateCircle_materialChart_regular graph F data k
          ⟨Sum.inr k,d⟩ rfl l (j f) t ht ht'
    · have hff : f' = f := by
        by_contra hn
        exact (F.isEmpty_refinedOpenShoreLabel_otherSlit α q f ⟨f',k⟩ hn l).false label
      subst f'
      obtain ⟨a,b,hab,hReg⟩ := F.commonRefined_slit_faceChart_affine_regular α data f k l
      exact ⟨_,fun _ _ ↦ rfl,fun t ht ↦
        ⟨(hReg t ht).2.1, (hReg t ht).2.2 ▸ sub_ne_zero.mpr hab.symm⟩⟩
  obtain ⟨η,hη,hReg⟩ := hExt
  obtain ⟨hDirected,hD⟩ := regular_materialChart_directed_edge (F.chart f) η (start i) hReg
  refine ⟨(F.chart f) ∘ (fun t : ℝ ↦ η (if start i then 1-t else t)), ?_,hD⟩
  intro t
  have hParam : η (if start i then 1-t.val else t.val) =
      slitDirectedEdgePath (materialSlitEdgePath Γ q) (s.1,start i) t := by
    have h := hDirected t
    simp only [slitDirectedEdgePath,materialSlitEdgePath] at h ⊢
    exact h.trans (hη (if start i then unitInterval.symm t else t).property)
  exact congrArg (F.chart f) (hParam.trans (hRead i t).symm)

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
