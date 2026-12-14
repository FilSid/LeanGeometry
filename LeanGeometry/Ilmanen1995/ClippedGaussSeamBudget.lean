module

public import LeanGeometry.Ilmanen1995.JointGaussRadialCuts
public import LeanGeometry.Ilmanen1995.ClippedMaterialLevelComponents
public import LeanGeometry.Ilmanen1995.FiniteSeamComponents
public import LeanGeometry.Ilmanen1995.SeamArclengthDiameter
import LeanGeometry.Ilmanen1995.FiniteSeamBallCover

/-! # Actual finite clipped seams on the selected surfaces -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace RegularMaterialScalarLevel

omit [SecondCountableTopology M] [Nonempty M] [MeasurableSpace E] [BorelSpace E] in
/-- The finitely many compact connected components of the clipped material
level have total ambient diameter bounded by the true arclength of the clip. -/
public theorem exists_clipped_components_with_diameter_budget
    {S : ProperImmersedSurfaceSlice M E} {f : M → ℝ} (L : RegularMaterialScalarLevel S f)
    (hf : Continuous f) (y : E) (s : ℝ) (hTransverse : L.TransverseToSphere y s) :
    let D := S.position ⁻¹' Metric.closedBall y s ∩ f ⁻¹' {L.value}
    ∃ (n : ℕ) (K : Fin n → Set M),
      (∀ i, IsCompact (K i) ∧ IsConnected (K i)) ∧
      Pairwise (fun i j ↦ Disjoint (K i) (K j)) ∧
      (⋃ i, K i) = D ∧
      (∑ i, L.arclength (K i)) = L.arclength D ∧
      (∑ i, ENNReal.ofReal (Metric.diam (S.position '' K i))) ≤ L.arclength D := by
  intro D
  have hD : IsCompact D :=
    (S.proper.isCompact_preimage (isCompact_closedBall y s)).inter_right
      (isClosed_singleton.preimage hf)
  obtain ⟨n,K,hK,hDisj,hCover,hMeasure⟩ := exists_fin_connectedComponents_of_isCompact hD
    (L.finite_connectedComponents_preimage_closedBall hf y s hTransverse)
  refine ⟨n,K,hK,hDisj,hCover,hMeasure _,?_⟩
  rw [← hMeasure L.arclength]
  refine Finset.sum_le_sum fun i _ ↦ L.ofReal_diam_image_le_arclength (hK i).1 (hK i).2.2 ?_
  intro p hp
  have h : p ∈ ⋃ j, K j := mem_iUnion.mpr ⟨i,hp⟩
  rw [hCover] at h
  exact h.2

end RegularMaterialScalarLevel

omit [SecondCountableTopology M] [T2Space M] [BorelSpace M] [Nonempty M]
  [MeasurableSpace E] [BorelSpace E] in
/-- From a finite family of compact material seams and an ambient diameter
budget, construct pairwise disjoint closed balls covering their projections
onto a fixed reference subspace, with a bound on the total covering radii. -/
public theorem exists_disjoint_projected_disks
    (S : ProperImmersedSurfaceSlice M E) {N : ℕ} {n : Fin N → ℕ}
    (K : ∀ i, Fin (n i) → Set M) (hK : ∀ i k, IsCompact (K i k))
    {B : ℝ≥0∞} (hBudget : (∑ i, ∑ k, ENNReal.ofReal (Metric.diam (S.position '' K i k))) ≤ B)
    (P : Submodule ℝ E) :
    ∃ (t : Finset (Σ i, Fin (n i))) (p : (Σ i, Fin (n i)) → P) (d : (Σ i, Fin (n i)) → ℝ),
      (∀ k ∈ t, 0 ≤ d k) ∧
      (∀ k ∈ t, ∀ l ∈ t, k ≠ l → Disjoint (Metric.closedBall (p k) (d k))
        (Metric.closedBall (p l) (d l))) ∧
      (⋃ i, ⋃ k, (P.orthogonalProjectionOnto ∘ S.position) '' K i k) ⊆
        ⋃ k ∈ t, Metric.closedBall (p k) (d k) ∧
      ENNReal.ofReal (∑ k ∈ t, d k) ≤ B := by
  classical
  let I := Σ i, Fin (n i)
  let A (k : I) := S.position '' K k.1 k.2
  obtain ⟨t,p,d,_,hd,hDisj,hCover,hSum⟩ := exists_pairwise_disjoint_closedBall_cover_orthogonalProjection
    P (Finset.univ : Finset I) A (fun k ↦ (hK k.1 k.2).image S.proper.continuous)
  refine ⟨t,p,d,hd,hDisj,?_,?_⟩
  · apply Subset.trans _ hCover
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp hi
    obtain ⟨v, hv, rfl⟩ := hk
    refine mem_iUnion₂.mpr ⟨⟨i,k⟩, Finset.mem_univ _, S.position v, ?_, rfl⟩
    exact mem_image_of_mem _ hv
  · refine (ENNReal.ofReal_le_ofReal hSum).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Metric.diam_nonneg), Fintype.sum_sigma]
    exact hBudget

/-- On the already selected slices, a single regular clipping sphere is
transverse to all their selected Gauss levels. The finite material seams
inside the sphere have total ambient diameter bounded by the original
curvature-controlled arclength budget. The sphere itself also satisfies
the physical boundary curvature estimate. -/
public theorem exists_transverse_clipped_gauss_seams_on_selected_smallCurvature_slices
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
    ∃ (N : ℕ) (e : Fin N → Fin 2 → E),
      (∀ i, Orthonormal ℝ (e i)) ∧
      (∀ P : SurfacePlane E, ∃ i, gaussTiltScore (e i) δ P.val < a) ∧
      ∃ r : ℝ, 0 < r ∧ ∃ c : ℝ≥0∞, c < ε ∧ Λ (Metric.closedBall x (3*r)) < c ∧
        ∀ᶠ j in atTop, (S j).curvatureEnergyMeasure (Metric.closedBall x (3*r)) < c ∧
          ∃ m : M, (S j).position m ∈ Metric.ball x (r/4) ∧
            let y := (S j).position m
            let B := Metric.ball y (2*r)
            let ρ (z : M) := ‖(S j).position z - y‖ / r
            let Q := ENNReal.ofReal ((N : ℝ) *
              (32 * Real.sqrt (Ω * (2*r)^2 * c.toReal) / (b - a)))
            B ⊆ Metric.closedBall x (3*r) ∧ (S j).curvatureEnergyMeasure B < c ∧
            ∃ (L : ∀ i, RegularMaterialScalarLevel (S j) ((S j).gaussTilt (e i) δ)) (u : ℝ),
              (∀ i, (L i).value ∈ Ioo a b) ∧ u ∈ Ioo 1 2 ∧
              (∀ i, (L i).TransverseToSphere y (r*u)) ∧
              (∀ z ∈ (S j).position ⁻¹' Metric.sphere y (r*u), ∃ k, z ∈ ((S j).charts k).source ∧
                fderiv ℝ (ρ ∘ (S j).inverse k) ((S j).charts k z) ≠ 0) ∧
              (∀ i, ((S j).gaussTilt (e i) δ ⁻¹' {(L i).value} ∩
                (S j).position ⁻¹' Metric.sphere y (r*u)).Finite) ∧
              (∑ i, (L i).arclength ((S j).position ⁻¹' B)) ≤ Q ∧
              (∃ (atlas : ℕ → OpenPartialHomeomorph M Plane) (q : ℕ → Plane → M)
                  (arc : Measure M),
                (S j).position ⁻¹' Metric.sphere y (r*u) ⊆ ⋃ k, (atlas k).source ∧
                (∀ k, Measurable (q k) ∧ EqOn (q k) (atlas k).symm (atlas k).target ∧
                  ContDiffOn ℝ 1 ((S j).position ∘ q k) (atlas k).target ∧
                  ∀ z ∈ (atlas k).source, ρ z ∈ Ioo 1 2 → (atlas k z).1 = ρ z) ∧
                (∀ k, arc.restrict (atlas k).source =
                  (volume.withDensity (fun v ↦
                    coareaSliceDensity ((S j).position ∘ q k) (atlas k).target (u,v))).map
                      (fun v ↦ q k (u,v))) ∧
                arc.restrict ((S j).position ⁻¹' Metric.sphere y (r*u)) = arc ∧
                (∫⁻ z, ENNReal.ofReal ((S j).secondFundamentalSq z) ∂arc) <
                  ENNReal.ofReal r⁻¹ * c) ∧
              ∃ (n : Fin N → ℕ) (K : ∀ i, Fin (n i) → Set M),
                (∀ i k, IsCompact (K i k) ∧ IsConnected (K i k)) ∧
                (∀ i, Pairwise (fun k l ↦ Disjoint (K i k) (K i l))) ∧
                (∀ i, (⋃ k, K i k) = (S j).position ⁻¹' Metric.closedBall y (r*u) ∩
                  (S j).gaussTilt (e i) δ ⁻¹' {(L i).value}) ∧
                (∑ i, ∑ k, ENNReal.ofReal (Metric.diam ((S j).position '' K i k))) ≤ Q ∧
                (∀ P : Submodule ℝ E,
                  ∃ (t : Finset (Σ i, Fin (n i))) (p : (Σ i, Fin (n i)) → P)
                    (d : (Σ i, Fin (n i)) → ℝ),
                    (∀ k ∈ t, 0 ≤ d k) ∧
                    (∀ k ∈ t, ∀ l ∈ t, k ≠ l →
                      Disjoint (Metric.closedBall (p k) (d k)) (Metric.closedBall (p l) (d l))) ∧
                    (⋃ i, ⋃ k, (P.orthogonalProjectionOnto ∘ (S j).position) '' K i k) ⊆
                      ⋃ k ∈ t, Metric.closedBall (p k) (d k) ∧
                    ENNReal.ofReal (∑ k ∈ t, d k) ≤ Q) ∧
                ∀ C : Set M, IsPreconnected C → C.Nonempty →
                  (∀ z ∈ C, ∀ i, (S j).gaussTilt (e i) δ z ≠ (L i).value) →
                  ∃ i, ∀ z ∈ C, (S j).gaussTilt (e i) δ z < (L i).value ∧
                    ∀ k, z ∈ ((S j).charts k).source →
                      Injective (fderiv ℝ
                        ((Submodule.span ℝ (range (e i))).orthogonalProjectionOnto ∘
                          ((S j).position ∘ (S j).inverse k)) ((S j).charts k z)) := by
  obtain ⟨N,e,he,hCover,r,hr,c,hc,hΛ,hLate⟩ :=
    exists_gaussTilt_cuts_on_selected_smallCurvature_slices S hC3 W Λ hV hA hΩ₀ hΩ
      hx hSmall hδ ha hab hTilt
  refine ⟨N,e,he,hCover,r,hr,c,hc,hΛ,?_⟩
  filter_upwards [hLate] with j hj
  obtain ⟨hFixed,m,hm,hSub,hCurv,L,hLevels,hLength,hLabel⟩ := hj
  let y := (S j).position m
  have hAnn : (S j).curvatureEnergyMeasure
      (Metric.ball y (2*r) \ Metric.closedBall y r) < c :=
    (measure_mono sdiff_subset).trans_lt hCurv
  obtain ⟨u,hu,hTrans,atlas,q,arc,_,hRegular,hAtl,hChart,hArc,hSupport,hEnergy⟩ :=
    (S j).exists_regular_radial_boundary_curvature_lt_transverse_to_levels L y hr hAnn
  have hf (i : Fin N) : Continuous ((S j).gaussTilt (e i) δ) :=
    (contDiff_gaussTiltScore (e i) hδ).continuous.comp
      (continuous_subtype_val.comp (S j).continuous_tangentPlane)
  have hrPos : 0 < r*u := mul_pos hr (lt_trans zero_lt_one hu.1)
  have hBndry (i : Fin N) : ((S j).gaussTilt (e i) δ ⁻¹' {(L i).value} ∩
      (S j).position ⁻¹' Metric.sphere y (r*u)).Finite :=
    (L i).finite_inter_sphere_of_vertical_fderiv_ne_zero (hf i) y hrPos.le
      (fun k t ht hval ↦ hTrans i k t ht
        ((sq_eq_sq₀ (norm_nonneg _) hrPos.le).mp hval))
  have hSubBall : Metric.closedBall y (r*u) ⊆ Metric.ball y (2*r) :=
    Metric.closedBall_subset_ball (by nlinarith [mul_lt_mul_of_pos_left hu.2 hr])
  choose n K hK hDisj hunion _ hDiam using fun i ↦
    (L i).exists_clipped_components_with_diameter_budget (hf i) y (r*u) (hTrans i)
  have hDiamBudget : (∑ i, ∑ k, ENNReal.ofReal (Metric.diam ((S j).position '' K i k))) ≤
      ENNReal.ofReal ((N : ℝ) * (32 * Real.sqrt (Ω * (2*r)^2 * c.toReal) / (b - a))) := by
    refine (Finset.sum_le_sum fun i _ ↦ (hDiam i).trans (measure_mono ?_)).trans hLength
    exact inter_subset_left.trans (preimage_mono hSubBall)
  exact ⟨hFixed,m,hm,hSub,hCurv,L,u,hLevels,hu,hTrans,hRegular,hBndry,hLength,
    ⟨atlas,q,arc,hAtl,hChart,hArc,hSupport,hEnergy⟩,n,K,hK,hDisj,hunion,hDiamBudget,
    exists_disjoint_projected_disks (S j) K (fun i k ↦ (hK i k).1) hDiamBudget,hLabel⟩

end LeanGeometry.Ilmanen1995
