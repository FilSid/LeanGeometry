module

public import LeanGeometry.Ilmanen1995.GaussPatchProjectionCover
public import LeanGeometry.Ilmanen1995.NativeProjectionBranchArea

/-! # Actual projected coverings on the already selected small-curvature slices -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Geometry obtained away from a large curvature atom. The covering base
excludes both the seam disks and the image of the clipping sphere. The
sheet count on a base component can be zero or greater than one. -/
@[expose] public def HasSelectedGaussProjectionCovers
    (S : ℕ → ProperImmersedSurfaceSlice M E) (Λ : Measure E) (Ω : ℝ)
    (x : E) (ε : ℝ≥0∞) (δ a b : ℝ) : Prop :=
    ∃ (N : ℕ) (e : Fin N → Fin 2 → E),
      (∀ i, Orthonormal ℝ (e i)) ∧
      (∀ P : SurfacePlane E, ∃ i, gaussTiltScore (e i) δ P.val < a) ∧
      ∃ r : ℝ, 0 < r ∧ ∃ c : ℝ≥0∞, c < ε ∧ Λ (Metric.closedBall x (3*r)) < c ∧
        ∀ᶠ j in atTop, (S j).curvatureEnergyMeasure (Metric.closedBall x (3*r)) < c ∧
          ∃ (m : M) (u : ℝ), (S j).position m ∈ Metric.ball x (r/4) ∧ u ∈ Ioo 1 2 ∧
            let y := (S j).position m
            let ρ (z : M) := ‖(S j).position z - y‖ / r
            let Q := ENNReal.ofReal ((N : ℝ) *
              (32 * Real.sqrt (Ω * (2*r)^2 * c.toReal) / (b - a)))
            Metric.ball y (2*r) ⊆ Metric.closedBall x (3*r) ∧
            (S j).curvatureEnergyMeasure (Metric.ball y (2*r)) < c ∧
            (∃ (atlas : ℕ → OpenPartialHomeomorph M Plane) (f : ℕ → Plane → M)
                (arc : Measure M),
              (S j).position ⁻¹' Metric.sphere y (r*u) ⊆ ⋃ k, (atlas k).source ∧
              (∀ k, Measurable (f k) ∧ EqOn (f k) (atlas k).symm (atlas k).target ∧
                ContDiffOn ℝ 1 ((S j).position ∘ f k) (atlas k).target ∧
                ∀ z ∈ (atlas k).source, ρ z ∈ Ioo 1 2 → (atlas k z).1 = ρ z) ∧
              (∀ k, arc.restrict (atlas k).source =
                (volume.withDensity (fun v ↦
                  coareaSliceDensity ((S j).position ∘ f k) (atlas k).target (u,v))).map
                    (fun v ↦ f k (u,v))) ∧
              arc.restrict ((S j).position ⁻¹' Metric.sphere y (r*u)) = arc ∧
              (∫⁻ z, ENNReal.ofReal ((S j).secondFundamentalSq z) ∂arc) <
                ENNReal.ofReal r⁻¹ * c) ∧
            ∃ (L : ∀ i, RegularMaterialScalarLevel (S j) ((S j).gaussTilt (e i) δ))
              (n : Fin N → ℕ) (K : ∀ i, Fin (n i) → Set M)
              (q : ℕ) (U : Fin q → Set M) (l : Fin q → Fin N),
              (∀ i, (L i).value ∈ Ioo a b) ∧
              (∀ i k, IsCompact (K i k) ∧ IsConnected (K i k)) ∧
              (∀ i, (⋃ k, K i k) = (S j).position ⁻¹' Metric.closedBall y (r*u) ∩
                (S j).gaussTilt (e i) δ ⁻¹' {(L i).value}) ∧
              (∑ i, ∑ k, ENNReal.ofReal (Metric.diam ((S j).position '' K i k))) ≤ Q ∧
              (∀ k, IsOpen (U k) ∧ IsConnected (U k) ∧
                frontier (U k) ⊆ ((S j).position ⁻¹' Metric.sphere y (r*u)) ∪
                  ⋃ i, (S j).gaussTilt (e i) δ ⁻¹' {(L i).value}) ∧
              Pairwise (fun k k' ↦ Disjoint (U k) (U k')) ∧
              (⋃ k, U k) = (S j).position ⁻¹' Metric.ball y (r*u) ∩
                {z | ∀ i, (S j).gaussTilt (e i) δ z ≠ (L i).value} ∧
              ∀ k,
                let P := Submodule.span ℝ (range (e (l k)))
                let π := P.orthogonalProjectionOnto
                let g := π ∘ (S j).position
                (∀ z ∈ U k, (S j).gaussTilt (e (l k)) δ z < (L (l k)).value) ∧
                (∀ (ν : Measure P) [ν.IsAddHaarMeasure],
                  ν (g '' ((S j).position ⁻¹' Metric.sphere y (r*u))) = 0) ∧
                ∃ (t : Finset (Σ i, Fin (n i))) (p : (Σ i, Fin (n i)) → P)
                  (d : (Σ i, Fin (n i)) → ℝ),
                  (∀ v ∈ t, 0 ≤ d v) ∧
                  (∀ v ∈ t, ∀ w ∈ t, v ≠ w →
                    Disjoint (Metric.closedBall (p v) (d v)) (Metric.closedBall (p w) (d w))) ∧
                  (⋃ i, ⋃ v, g '' K i v) ⊆ ⋃ v ∈ t, Metric.closedBall (p v) (d v) ∧
                  ENNReal.ofReal (∑ v ∈ t, d v) ≤ Q ∧
                  let B := (S j).projectionBaseOffSeamsAndSphere π y (r*u) t p d
                  IsOpen B ∧ IsCompact (g '' ((S j).position ⁻¹' Metric.sphere y (r*u))) ∧
                  IsProperMap (B.restrictPreimage ((U k).domRestrict g)) ∧
                  IsCoveringMapOn ((U k).domRestrict g) B ∧
                  (∀ V : Set P, IsOpen V → V ⊆ B →
                    ∀ z ∈ U k, g z ∈ V → ∀ i, z ∈ ((S j).charts i).source →
                    ∃ b : OpenPartialHomeomorph M P, z ∈ b.source ∧
                      b.source ⊆ U k ∩ ((S j).charts i).source ∧
                      b.target ⊆ V ∧ EqOn b g b.source ∧
                      ContDiffOn ℝ 2 ((S j).charts i ∘ b.symm) b.target ∧
                      ContDiffOn ℝ 2 ((S j).position ∘ b.symm) b.target) ∧
                  ∀ w ∈ B, let D := connectedComponentIn B w
                    IsOpen D ∧ IsProperMap (D.restrictPreimage ((U k).domRestrict g)) ∧
                    IsCoveringMapOn ((U k).domRestrict g) D ∧
                    ∃ m' : ℕ,
                      (∀ v ∈ D, (U k ∩ g ⁻¹' {v}).Finite ∧ Nat.card ↥(U k ∩ g ⁻¹' {v}) = m') ∧
                      (0 < m' ↔ ∃ z ∈ U k, g z ∈ D) ∧
                      (0 < m' → D ⊆ g '' U k) ∧
                      ∀ b : P ≃ₗᵢ[ℝ] ℂ, (m' : ℝ≥0∞) * volume (b '' D) ≤
                        (S j).area (U k ∩ g ⁻¹' D)

/-- On the same selected slices, every open Gauss complement component
is assigned its actual reference projection. Outside the projected seam
disks and the independent clipping-sphere image, the actual material
restriction is a proper finite covering, with smooth local inverses
and a constant material sheet count on each connected base branch. -/
public theorem exists_gauss_patch_projection_covers_on_selected_smallCurvature_slices
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (hC3 : ∀ j i, ContDiffOn ℝ 3 ((S j).position ∘ (S j).inverse i) ((S j).charts i).target)
    (W : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W]
    (Λ : Measure E) [Λ.OuterRegular]
    (hV : VagueMeasureTendsto (fun j ↦ (S j).varifold) atTop W)
    (hA : VagueMeasureTendsto (fun j ↦ (S j).curvatureEnergyMeasure) atTop Λ)
    {Ω : ℝ} (hΩ₀ : 0 ≤ Ω)
    (hΩ : ∀ j y r, 0 < r →
      surfaceVarifoldMass (S j).varifold (Metric.ball y r) ≤ ENNReal.ofReal (Ω * r^2))
    {x : E} (hx : x ∈ (surfaceVarifoldMass W).support) {ε : ℝ≥0∞} (hSmall : Λ {x} < ε)
    {δ a b : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hab : a < b)
    (hTilt : 2 * Real.sqrt (b ^ 2 + 2 * δ * b) < 1) :
    HasSelectedGaussProjectionCovers S Λ Ω x ε δ a b := by
  obtain ⟨N,e,he,hCover,r,hr,c,hc,hΛ,hLate⟩ :=
    exists_normal_crossing_clipped_gauss_seams_on_selected_smallCurvature_slices
      S hC3 W Λ hV hA hΩ₀ hΩ hx hSmall hδ ha hab hTilt
  refine ⟨N,e,he,hCover,r,hr,c,hc,hΛ,?_⟩
  filter_upwards [hLate] with j hj
  obtain ⟨hFixed,m,hm,hOut,hCurv,L,u,hLevels,hu,_,_,_,_,_,_,_,_,_,_,
    ⟨q,U,hRegions,hRegionsDisj,hRegionsCover⟩,_,⟨aRad,pRad,arc,hRadCover,hRadCharts,hArc,hOn,hEnergy⟩,
    n,K,hK,_,hSeamUnion,hDiam,hDisks,hLabel⟩ := hj
  let y := (S j).position m
  let A := ⋃ i, (S j).gaussTilt (e i) δ ⁻¹' {(L i).value}
  have hU (k : Fin q) :
      U k ⊆ (S j).position ⁻¹' Metric.ball y (r*u) ∩ {z | ∀ i, (S j).gaussTilt (e i) δ z ≠ (L i).value} :=
    hRegionsCover ▸ subset_iUnion U k
  have hRef (k : Fin q) := hLabel (U k) (hRegions k).2.1.2 (hRegions k).2.1.1
    (fun z hz ↦ (hU k hz).2)
  choose l hl using hRef
  refine ⟨hFixed,m,u,hm,hu,hOut,hCurv,⟨aRad,pRad,arc,hRadCover,hRadCharts,hArc,hOn,hEnergy⟩,
    L,n,K,q,U,l,hLevels,hK,hSeamUnion,hDiam,hRegions,hRegionsDisj,hRegionsCover,?_⟩
  intro k P π g
  have hDim : Module.finrank ℝ P = 2 := by
    simp only [P, finrank_span_eq_card (he (l k)).linearIndependent, Fintype.card_fin]
  obtain ⟨t,p,d,hd,hD,hCoverD,hSum⟩ := hDisks P
  have hForbid : g '' (((S j).position ⁻¹' Metric.closedBall y (r*u)) ∩ A) ⊆
      ⋃ v ∈ t, Metric.closedBall (p v) (d v) := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz.2
    have hki : z ∈ ⋃ v, K i v := hSeamUnion i |>.symm ▸ ⟨hz.1,hi⟩
    obtain ⟨v,hv⟩ := mem_iUnion.mp hki
    exact hCoverD (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨v,mem_image_of_mem _ hv⟩⟩)
  refine ⟨fun z hz ↦ (hl k z hz).1,?_,t,p,d,hd,hD,hCoverD,hSum,?_⟩
  · intro ν hν
    exact ((S j).isCompact_and_measure_projected_regular_radialSphere_eq_zero ν hDim π y hr hu
      aRad pRad hRadCover (fun i ↦ (hRadCharts i).2.1) (fun i ↦ (hRadCharts i).2.2.1)
      (fun i ↦ (hRadCharts i).2.2.2)).2
  · obtain ⟨hB,hSphere,hProper,hCover,hCharts,hBranch⟩ :=
      (S j).proper_finite_projection_cover_of_clipped_patch π hDim (hRegions k).1 y (r*u)
        ((hU k).trans inter_subset_left) (hRegions k).2.2 t p d hForbid
        (fun i z hz hi ↦ (hl k z hz).2 i hi)
    refine ⟨hB,hSphere,hProper,hCover,hCharts,?_⟩
    intro w hw D
    obtain ⟨hD,hProperD,hCoverD,m',hCount,hPos,hSurj⟩ := hBranch w hw
    refine ⟨hD,hProperD,hCoverD,m',hCount,hPos,hSurj,?_⟩
    intro b
    have hwD : w ∈ D := mem_connectedComponentIn hw
    have hBudget := (S j).native_cover_fiber_card_mul_area_le_area P b
      (hRegions k).1.measurableSet hD isPreconnected_connectedComponentIn hwD hCoverD (hCount w hwD).1
    change (Nat.card ↥(U k ∩ g ⁻¹' {w}) : ℝ≥0∞) * volume (b '' D) ≤
      (S j).area (U k ∩ g ⁻¹' D) at hBudget
    rw [(hCount w hwD).2] at hBudget
    exact hBudget

end LeanGeometry.Ilmanen1995
