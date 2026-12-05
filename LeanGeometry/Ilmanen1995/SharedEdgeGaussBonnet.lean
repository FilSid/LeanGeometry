module

public import LeanGeometry.Ilmanen1995.TriangulatedMaterialArea
public import LeanGeometry.Ilmanen1995.CurvedTriangleGaussBonnet
public import LeanGeometry.Ilmanen1995.SharedEdgeReparametrization
import Mathlib.Tactic.FinCases

/-! # Gauss–Bonnet across differently parametrized material seams -/

namespace LeanGeometry.Ilmanen1995

open Filter Function InnerProductGeometry MeasureTheory Set
open LeanGeometry.Huisken1990 (surfaceDensity)
open scoped BigOperators ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)
local notation "I" => Icc (0 : ℝ) 1
local notation "I°" => Ioo (0 : ℝ) 1

variable {M E T EI EB VI VB : Type*} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype T] [Fintype EI] [Fintype EB] [Fintype VI] [Fintype VB]

/-- Adjacent face sides cancel when their regular material arcs have
the same closed image, reversed endpoints and opposite conormals at
the same material point. Their speeds need not agree. -/
public theorem integral_gauss_add_boundary_eq_euler_of_shared_material_edges
    [MeasurableSpace M] (μ : Measure M) (piece : T → Set M) (K : M → ℝ)
    (hPiece : ∀ t, NullMeasurableSet (piece t) μ)
    (hDisjoint : Pairwise (AEDisjoint μ on piece)) (hK : IntegrableOn K (⋃ t, piece t) μ)
    (sides : T × Fin 3 ≃ (EI × Fin 2) ⊕ EB)
    (X : M → E) (edge : T × Fin 3 → ℝ → M) (normal : T × Fin 3 → ℝ → E)
    (hCont : ∀ s, ContinuousOn (edge s) I) (hInj : ∀ s, InjOn (edge s) I)
    (hSmooth : ∀ s, ContDiffOn ℝ 2 (X ∘ edge s) I°)
    (hVelocity : ∀ s t, t ∈ I° → deriv (X ∘ edge s) t ≠ 0)
    (hSeam : ∀ e : EI,
      let a := sides.symm (Sum.inl (e,0))
      let b := sides.symm (Sum.inl (e,1))
      edge b '' I = edge a '' I ∧
      (edge b 0 = edge a 1 ∧ edge b 1 = edge a 0) ∧
      (∀ s ∈ I°, ∀ t ∈ I°, edge b s = edge a t → normal b s = -normal a t))
    (tail : EB → VB) (hTail : ∀ v : VB, ∃! e, tail e = v)
    (vertex : T × Fin 3 → VI ⊕ VB) (angles : T × Fin 3 → ℝ)
    (hInterior : ∀ v : VI, vertexAngleSum vertex angles (Sum.inl v) = 2 * Real.pi)
    (hBoundary : ∀ v : VB, vertexAngleSum vertex angles (Sum.inr v) = Real.pi)
    (hTurning : ∀ t : T,
      (∫ x in piece t, K x ∂μ) +
        (∑ j : Fin 3, ∫ s in (0 : ℝ)..1,
          signedGeodesicEdgeDensity (X ∘ edge (t,j)) (normal (t,j)) s) +
        (∑ j : Fin 3, (Real.pi - angles (t,j))) = 2 * Real.pi) :
    (∫ x in ⋃ t, piece t, K x ∂μ) +
      (∑ e : EB, ∫ s in (0 : ℝ)..1,
        signedGeodesicEdgeDensity (X ∘ edge (sides.symm (Sum.inr e)))
          (normal (sides.symm (Sum.inr e))) s) =
      2 * Real.pi * ((Fintype.card VI : ℝ) + Fintype.card VB -
        Fintype.card EI - Fintype.card EB + Fintype.card T) := by
  let density (c : T × Fin 3) := signedGeodesicEdgeDensity (X ∘ edge c) (normal c)
  let inside (e : EI) := density (sides.symm (Sum.inl (e,0)))
  let boundary (e : EB) := density (sides.symm (Sum.inr e))
  have hCancel (e : EI) : (∫ s in (0 : ℝ)..1, density (sides.symm (Sum.inl (e,1))) s) =
      -(∫ s in (0 : ℝ)..1, inside e s) := by
    obtain ⟨hImage,hEnds,hOpp⟩ := hSeam e
    exact integral_signedGeodesicEdgeDensity_cancel_of_reverse_sharedEdge
      zero_lt_one zero_lt_one (hCont _) (hCont _) (hInj _) (hInj _)
      hImage hEnds X (hSmooth _) (hSmooth _) (hVelocity _) (hVelocity _)
      (normal _) (normal _) hOpp
  have hSide (c : T × Fin 3) : (∫ s in (0 : ℝ)..1, density c s) =
      orientedSideIntegral inside boundary (sides c) := by
    suffices ∀ s, (∫ t in (0 : ℝ)..1, density (sides.symm s) t) =
        orientedSideIntegral inside boundary s by
      simpa only [sides.symm_apply_apply] using this (sides c)
    rintro (⟨e,j⟩ | e)
    · fin_cases j
      · simp only [orientedSideIntegral, Fin.zero_eta, ite_true, inside]
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        simpa only [orientedSideIntegral, Fin.mk_one, ite_eq_right h10,
          intervalIntegral_reverse_signed_edge] using hCancel e
    · rfl
  exact integral_gauss_add_boundary_eq_euler_of_triangulation_data μ piece K hPiece hDisjoint hK
    sides inside boundary tail hTail vertex angles hInterior hBoundary
    (fun t ↦ by simpa only [← hSide] using hTurning t)

omit [Fintype T] [Fintype EI] [Fintype EB] [Fintype VI] [Fintype VB] in
private theorem injective_coordinateTriangleEdge (j : Fin 3) :
    Injective (coordinateTriangleEdge j) := by
  intro s t ht
  fin_cases j
  · exact congrArg Prod.fst ht
  · exact congrArg Prod.snd ht
  · have h : 1 - s = 1 - t := congrArg Prod.snd ht
    linarith

/-- Actual Gauss–Bonnet for a boundary-adapted union of positively
parametrized smooth material faces with shared sides of possibly
different parametrizations. The induced Gram measure, face-local
Gauss–Bonnet, and cancellation across the genuine material sides are
all used in the equality. -/
public theorem integral_gauss_add_boundary_eq_euler_of_positive_triangles_shared_edges
    [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ] (X : M → E)
    (a : T → OpenPartialHomeomorph M Plane) (p : T → Plane → M)
    (hp : ∀ i, Measurable (p i)) (hInv : ∀ i, EqOn (p i) (a i).symm (a i).target)
    (F : T → Plane → E) (hF : ∀ i, ContDiff ℝ 3 (F i))
    (hFchart : ∀ i, EqOn (F i) (X ∘ p i) (a i).target)
    (hμ : ∀ i, μ.restrict (a i).source =
      (volume.withDensity (coareaAreaDensity (F i) (a i).target)).map (p i))
    (q : T → Plane → Plane) (hq : ∀ i, ContDiff ℝ 2 (q i))
    (hqInj : ∀ i, InjOn (q i) standardCoordinateTriangle)
    (hImage : ∀ i, MapsTo (q i) standardCoordinateTriangle (a i).target)
    (hDisjoint : Pairwise (Disjoint on fun i ↦ (p i ∘ q i) '' interior standardCoordinateTriangle))
    (cut : Set M) (hInside : cut ⊆ ⋃ i, (p i ∘ q i) '' standardCoordinateTriangle)
    (hRemoved : (⋃ i, (p i ∘ q i) '' standardCoordinateTriangle) \ cut ⊆
      ⋃ i, (p i ∘ q i) '' frontier standardCoordinateTriangle)
    (b : T → Plane → Module.Basis (Fin 2) ℝ Plane) (P : T → Fin 2 → Plane → Plane)
    (hP : ∀ i j, ContDiff ℝ 2 (P i j))
    (hPVal : ∀ i, ∀ z ∈ q i '' standardCoordinateTriangle, ∀ j, P i j z = b i z j)
    (hFrame : ∀ i, ∀ z ∈ q i '' standardCoordinateTriangle,
      ∀ᶠ y in 𝓝 z, Orthonormal ℝ (fun j ↦ fderiv ℝ (F i) y (P i j y)))
    (hPositive : ∀ i, ∀ z ∈ standardCoordinateTriangle,
      0 < (b i (q i z)).det (fun j ↦ fderiv ℝ (q i) z (frame j)))
    (K : M → ℝ) (hKMeas : Measurable K)
    (hK : ContinuousOn K (⋃ i, (p i ∘ q i) '' standardCoordinateTriangle))
    (hCurvature : ∀ i, ∀ z ∈ q i '' standardCoordinateTriangle,
      K (p i z) = chartCurvatureNumerator (inducedChartMetric (F i)) z (b i z))
    (sides : T × Fin 3 ≃ (EI × Fin 2) ⊕ EB)
    (tail : EB → VB) (hTail : ∀ v : VB, ∃! e, tail e = v)
    (vertex : T × Fin 3 → VI ⊕ VB) :
    let σ (c : T × Fin 3) := q c.1 ∘ coordinateTriangleEdge c.2
    let edge (c : T × Fin 3) := p c.1 ∘ σ c
    let γ (c : T × Fin 3) := F c.1 ∘ σ c
    let normal (c : T × Fin 3) := orientedEdgeConormal (γ c)
      ((fun z ↦ fderiv ℝ (F c.1) z (P c.1 0 z)) ∘ σ c)
      ((fun z ↦ fderiv ℝ (F c.1) z (P c.1 1 z)) ∘ σ c)
    let angles (c : T × Fin 3) := angle (-(deriv (γ c) 1)) (deriv (γ (c.1,c.2+1)) 0)
    (∀ e : EI,
      let a := sides.symm (Sum.inl (e,0))
      let b := sides.symm (Sum.inl (e,1))
      edge b '' I = edge a '' I ∧
      (edge b 0 = edge a 1 ∧ edge b 1 = edge a 0) ∧
      (∀ s ∈ I°, ∀ t ∈ I°, edge b s = edge a t → normal b s = -normal a t)) →
    (∀ v : VI, vertexAngleSum vertex angles (Sum.inl v) = 2 * Real.pi) →
    (∀ v : VB, vertexAngleSum vertex angles (Sum.inr v) = Real.pi) →
    (∫ x in cut, K x ∂μ) +
      (∑ e : EB, ∫ s in (0 : ℝ)..1,
        signedGeodesicEdgeDensity (X ∘ edge (sides.symm (Sum.inr e)))
          (normal (sides.symm (Sum.inr e))) s) =
      2 * Real.pi * ((Fintype.card VI : ℝ) + Fintype.card VB -
        Fintype.card EI - Fintype.card EB + Fintype.card T) := by
  intro σ edge γ normal angles hSeam hIntFan hBdFan
  let D := standardCoordinateTriangle
  let face (i : T) := (p i ∘ q i) '' D
  have hF₁ (i : T) : ContDiffOn ℝ 1 (F i) (a i).target := ((hF i).of_le (by decide)).contDiffOn
  have hqd (i : T) : DifferentiableOn ℝ (q i) D := ((hq i).differentiable (by decide)).differentiableOn
  obtain ⟨hCompact,hAEDisj⟩ := compact_aedisjoint_material_triangle_images
    μ a p hp hInv F hμ q hqd hImage hDisjoint
  have hConn (c : T × Fin 3) : Continuous (coordinateTriangleEdge c.2) :=
    (contDiff_coordinateTriangleEdge _).continuous
  have hMaps (c : T × Fin 3) : MapsTo (σ c) I (a c.1).target := fun t ht ↦
    hImage _ (coordinateTriangleEdge_mem _ ht)
  have hC (c : T × Fin 3) : ContinuousOn (edge c) I :=
    ((a c.1).symm.continuousOn.congr (hInv c.1)).comp
      (((hq c.1).continuous.comp (hConn c)).continuousOn) (hMaps c)
  have hI (c : T × Fin 3) : InjOn (edge c) I := by
    intro s hs t ht he
    change p c.1 (σ c s) = p c.1 (σ c t) at he
    rw [hInv c.1 (hMaps c hs),hInv c.1 (hMaps c ht)] at he
    exact injective_coordinateTriangleEdge c.2 (hqInj c.1
      (coordinateTriangleEdge_mem c.2 hs) (coordinateTriangleEdge_mem c.2 ht)
      ((a c.1).symm.injOn (hMaps c hs) (hMaps c ht) he))
  have hEdgeEq (c : T × Fin 3) : EqOn (X ∘ edge c) (γ c) I :=
    fun _ ht ↦ (hFchart c.1 (hMaps c ht)).symm
  have hγ (c : T × Fin 3) : ContDiff ℝ 2 (γ c) := by
    have hEdge : ContDiff ℝ 2 (coordinateTriangleEdge c.2) := by
      rcases c with ⟨i,j⟩
      fin_cases j <;> simp [coordinateTriangleEdge] <;> fun_prop
    exact ((hF c.1).of_le (by decide)).comp ((hq c.1).comp hEdge)
  have hSmooth (c : T × Fin 3) : ContDiffOn ℝ 2 (X ∘ edge c) I° :=
    (hγ c).contDiffOn.congr ((hEdgeEq c).mono Ioo_subset_Icc_self)
  have hVelocity (c : T × Fin 3) (t : ℝ) (ht : t ∈ I°) : deriv (X ∘ edge c) t ≠ 0 := by
    have hNear : X ∘ edge c =ᶠ[𝓝 t] γ c :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) (fun _ hu ↦ hEdgeEq c (Ioo_subset_Icc_self hu))
    rw [hNear.deriv_eq]
    have hz : coordinateTriangleEdge c.2 t ∈ D := coordinateTriangleEdge_mem c.2 (Ioo_subset_Icc_self ht)
    have hqz : q c.1 (coordinateTriangleEdge c.2 t) ∈ q c.1 '' D := mem_image_of_mem _ hz
    have hOrtho : Orthonormal ℝ (fun j ↦ fderiv ℝ (F c.1) (q c.1 (coordinateTriangleEdge c.2 t))
        (b c.1 (q c.1 (coordinateTriangleEdge c.2 t)) j)) := by
      simpa only [hPVal c.1 _ hqz] using (hFrame c.1 _ hqz).self_of_nhds
    exact (orientedEdgeConormal_curvedTriangle_inward (b c.1) c.2
      ((hq c.1).differentiable (by decide) _) ((hF c.1).differentiable (by decide) _)
      hOrtho (hPositive c.1 _ hz)).1
  have hTurning (i : T) :
      (∫ x in face i, K x ∂μ) +
        (∑ j : Fin 3, ∫ s in (0 : ℝ)..1,
          signedGeodesicEdgeDensity (X ∘ edge (i,j)) (normal (i,j)) s) +
        (∑ j : Fin 3, (Real.pi - angles (i,j))) = 2 * Real.pi := by
    have hArea : (∫ x in face i, K x ∂μ) =
        ∫ z in q i '' D, K (p i z) * surfaceDensity (F i) frame z := by
      simpa only [face, image_comp] using integral_material_chart_image_eq_integral_surfaceDensity
        μ (a i) (p i) (hp i) (hInv i) (F i) (hF₁ i) (hμ i)
        (isCompact_standardCoordinateTriangle.image (hq i).continuous)
        (image_subset_iff.mpr (hImage i)) K hKMeas
    have hFaceSet : MeasurableSet (q i '' D) :=
      (isCompact_standardCoordinateTriangle.image (hq i).continuous).isClosed.measurableSet
    have hEq (j : Fin 3) : (∫ s in (0 : ℝ)..1,
          signedGeodesicEdgeDensity (X ∘ edge (i,j)) (normal (i,j)) s) =
        ∫ s in (0 : ℝ)..1, signedGeodesicEdgeDensity (γ (i,j)) (normal (i,j)) s :=
      integral_signedGeodesicEdgeDensity_congr (hEdgeEq _) (fun _ _ ↦ rfl)
    rw [hArea, setIntegral_congr_fun hFaceSet
      (fun z hz ↦ congrArg (· * surfaceDensity (F i) frame z) (hCurvature i z hz))]
    simp_rw [hEq]
    exact integral_gaussBonnet_curvedTriangle (hF i) (b i) (P i) (hP i)
      (q i) (hq i) (hqInj i) (hPVal i) (hFrame i) (hPositive i)
  rw [setIntegral_congr_set (material_open_cut_ae_eq_of_triangle_cover
    μ a p hp hInv F hμ q hqd hImage hInside hRemoved)]
  exact integral_gauss_add_boundary_eq_euler_of_shared_material_edges μ face K
    (fun i ↦ (hCompact i).isClosed.measurableSet.nullMeasurableSet) hAEDisj
    (hK.integrableOn_compact (isCompact_iUnion hCompact)) sides X edge normal hC hI hSmooth hVelocity
    hSeam tail hTail vertex angles hIntFan hBdFan hTurning

end LeanGeometry.Ilmanen1995
