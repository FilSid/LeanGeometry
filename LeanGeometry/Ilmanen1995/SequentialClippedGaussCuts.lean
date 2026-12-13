module

public import LeanGeometry.Ilmanen1995.SequentialGaussCuts
public import LeanGeometry.Ilmanen1995.ClippedGaussSeamBudget
import LeanGeometry.Ilmanen1995.MaterialArrangementComponents
import LeanGeometry.Ilmanen1995.OpenSeamComplement
import LeanGeometry.Ilmanen1995.RegularRadii
import LeanGeometry.Ilmanen1995.ScalarSard
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Compactness.Lindelof

/-! # Joint radial and Gauss normal crossings on the selected slices -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Almost every normalized radius in the open annulus is regular for
squared distance in every original material chart. -/
public theorem ProperImmersedSurfaceSlice.ae_sqRadius_regular_in_original_charts
    (S : ProperImmersedSurfaceSlice M E) (y : E) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ u ∂(volume.restrict (Ioo (1 : ℝ) 2)), ∀ k v, v ∈ (S.charts k).target →
      ‖S.position (S.inverse k v) - y‖ ^ 2 = (R*u)^2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse k z) - y‖ ^ 2) v ≠ 0 := by
  let g (k : ℕ) (z : Plane) := ‖S.position (S.inverse k z) - y‖ ^ 2
  have hC (k : ℕ) : ContDiffOn ℝ 2 (g k) (S.charts k).target :=
    (contDiff_norm_sq ℝ).comp_contDiffOn ((S.smooth k).sub contDiffOn_const)
  let G (s : ℝ) : Prop :=
    ∀ k z, z ∈ (S.charts k).target → g k z = s → fderiv ℝ (g k) z ≠ 0
  have hG : ∀ᵐ s ∂volume, G s := ae_all_iff.mpr fun k ↦ by
    have hNull := volume_image_critical_points_eq_zero_of_contDiffOn (S.charts k).open_target (hC k)
    have hAE : ∀ᵐ s ∂volume, s ∉ g k '' {v ∈ (S.charts k).target | fderiv ℝ (g k) v = 0} :=
      ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hNull)
    exact hAE.mono fun s hs v hv heq hZero ↦ hs ⟨v,⟨hv,hZero⟩,heq⟩
  have hPos : ∀ᵐ s ∂volume, 0 < s → G (s^2) := by
    rw [ae_iff]
    simpa only [not_imp, mem_ofPred_eq] using volume_positive_sq_preimage_eq_zero (ae_iff.mp hG)
  have hScale : QuasiMeasurePreserving (fun u : ℝ ↦ R*u) volume volume := by
    simpa only [smul_eq_mul] using Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hR.ne'
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (hScale.ae hPos)] with u hu h
  exact h (mul_pos hR (zero_lt_one.trans hu.1))

variable [SecondCountableTopology M]

/-- The image of the discrete material crossings under normalized radius
is countable. Thus almost every clipping sphere avoids every pair crossing. -/
public theorem ae_normalized_radius_avoids_level_pair_intersections
    {S : ProperImmersedSurfaceSlice M E} {ι : Type*} [Countable ι] [LT ι]
    {f : ι → M → ℝ} (L : ∀ i, RegularMaterialScalarLevel S (f i))
    (hf : ∀ i k, ContDiffOn ℝ 1 (f i ∘ S.inverse k) (S.charts k).target)
    (hPair : ∀ i j, i < j → (L i).IsTransverseToValue (f j) (L j).value)
    (y : E) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ u ∂volume, ∀ i j, i < j →
      Disjoint (f i ⁻¹' {(L i).value} ∩ f j ⁻¹' {(L j).value})
        (S.position ⁻¹' Metric.sphere y (R*u)) := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i < j
  · let A := f i ⁻¹' {(L i).value} ∩ f j ⁻¹' {(L j).value}
    let ρ (z : M) := ‖S.position z - y‖ / R
    have hDiscrete : IsDiscrete A :=
      (L i).isDiscrete_inter_of_isTransverseToValue (f j) (hf j) (hPair i j hij)
    have hCount : A.Countable := IsLindelof.of_coe.countable_of_isDiscrete hDiscrete
    have hNull := (hCount.image ρ).measure_zero (volume : Measure ℝ)
    have hAE : ∀ᵐ u ∂volume, u ∉ ρ '' A :=
      ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hNull)
    filter_upwards [hAE] with u hu _
    refine disjoint_left.mpr fun z hz hz' ↦ hu ⟨z,hz,?_⟩
    rw [show ρ z = dist (S.position z) y / R from by rw [dist_eq_norm],
      Metric.mem_sphere.mp hz', mul_comm R u, mul_div_cancel_right₀ _ hR.ne']
  · exact Eventually.of_forall fun _ h ↦ (hij h).elim

variable [T2Space M] [BorelSpace M] [Nonempty M] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [SecondCountableTopology M] [T2Space M] [BorelSpace M] [Nonempty M]
  [MeasurableSpace E] [BorelSpace E] in
private theorem finite_complements_of_normal_crossing_levels
    (S : ProperImmersedSurfaceSlice M E) {N : ℕ} {f : Fin N → M → ℝ}
    (L : ∀ i, RegularMaterialScalarLevel S (f i))
    (hf : ∀ i j, ContDiffOn ℝ 1 (f i ∘ S.inverse j) (S.charts j).target)
    (hReg : ∀ i j x, x ∈ (S.charts j).source → f i x = (L i).value →
      fderiv ℝ (f i ∘ S.inverse j) (S.charts j x) ≠ 0)
    (hPair : ∀ i j, i < j → (L i).IsTransverseToValue (f j) (L j).value)
    (hTriple : ∀ i j k, i < j → j < k →
      Disjoint (f i ⁻¹' {(L i).value} ∩ f j ⁻¹' {(L j).value}) (f k ⁻¹' {(L k).value}))
    (y : E) {s : ℝ} (hs : 0 ≤ s)
    (hAway : ∀ i j, i < j → Disjoint (f i ⁻¹' {(L i).value} ∩ f j ⁻¹' {(L j).value})
      (S.position ⁻¹' Metric.sphere y s))
    (hSphere : ∀ i, (L i).TransverseToSphere y s)
    (hRegularSphere : ∀ k v, v ∈ (S.charts k).target →
      ‖S.position (S.inverse k v) - y‖ ^ 2 = s^2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse k z) - y‖ ^ 2) v ≠ 0) :
    Finite (ConnectedComponents ↥(S.position ⁻¹' Metric.ball y s ∩
      {x | ∀ i, f i x ≠ (L i).value})) ∧
    Finite (ConnectedComponents ↥(S.position ⁻¹' Metric.closedBall y s ∩
      {x | ∀ i, f i x ≠ (L i).value})) := by
  let g (z : M) := ‖S.position z - y‖ ^ 2
  have hg (j : ℕ) : ContDiffOn ℝ 1 (g ∘ S.inverse j) (S.charts j).target :=
    (contDiff_norm_sq ℝ).comp_contDiffOn (((S.smooth j).of_le (by norm_num)).sub contDiffOn_const)
  have hInv (j : ℕ) (x : M) (hx : x ∈ (S.charts j).source) :
      S.inverse j (S.charts j x) = x :=
    (S.inverse_eq j ((S.charts j).map_source hx)).trans ((S.charts j).left_inv hx)
  have hAsc (j : ℕ) (x : M) (hx : x ∈ (S.charts j).source) (i k : Fin N) (hik : i < k)
      (hi : f i x = (L i).value) (hk : f k x = (L k).value) :
      LinearIndependent ℝ ![fderiv ℝ (f i ∘ S.inverse j) (S.charts j x),
        fderiv ℝ (f k ∘ S.inverse j) (S.charts j x)] := by
    have hz := (S.charts j).map_source hx
    have hd := ((hf i j).differentiableOn one_ne_zero).differentiableAt ((S.charts j).open_target.mem_nhds hz)
    exact (L i).linearIndependent_fderiv_pair_at_intersection_of_transverse (f k) (hf k)
      (hPair i k hik) hz hd (by rwa [hInv j x hx]) (by rwa [hInv j x hx])
  have hBadTriple (x : M) (i j k : Fin N) (hij : i < j) (hjk : j < k)
      (hi : f i x = (L i).value) (hj : f j x = (L j).value) (hk : f k x = (L k).value) : False :=
    disjoint_left.mp (hTriple i j k hij hjk) ⟨hi,hj⟩ hk
  refine S.finite_connectedComponents_ball_off_transverse_levels f (fun i ↦ (L i).value)
    y hs hf (fun j x hx i ↦ hReg i j x hx) ?_ ?_ ?_ ?_ ?_
  · intro j x hx i k hik hi hk
    rcases lt_or_gt_of_ne hik with hik' | hki
    · exact hAsc j x hx i k hik' hi hk
    · let sw := Equiv.swap (0 : Fin 2) 1
      have hLI := (hAsc j x hx k i hki hk hi).comp sw sw.injective
      convert hLI using 1
      funext l
      fin_cases l <;> simp [sw]
  · intro x i j k hij hik hjk hi hj hk
    rcases lt_or_gt_of_ne hij with hij' | hji
    · rcases lt_or_gt_of_ne hjk with hjk' | hkj
      · exact hBadTriple x i j k hij' hjk' hi hj hk
      · rcases lt_or_gt_of_ne hik with hik' | hki
        · exact hBadTriple x i k j hik' hkj hi hk hj
        · exact hBadTriple x k i j hki hij' hk hi hj
    · rcases lt_or_gt_of_ne hik with hik' | hki
      · exact hBadTriple x j i k hji hik' hj hi hk
      · rcases lt_or_gt_of_ne hjk with hjk' | hkj
        · exact hBadTriple x j k i hjk' hki hj hk hi
        · exact hBadTriple x k j i hkj hji hk hj hi
  · intro j x hx heq
    exact hRegularSphere j _ ((S.charts j).map_source hx) (by rwa [hInv j x hx])
  · intro j x hx i hi hr
    have hz := (S.charts j).map_source hx
    have hd := ((hf i j).differentiableOn one_ne_zero).differentiableAt ((S.charts j).open_target.mem_nhds hz)
    have ht : (L i).IsTransverseToValue g (s^2) := by
      intro k t ht hv
      exact hSphere i k t ht ((sq_eq_sq₀ (norm_nonneg _) hs).mp hv)
    exact (L i).linearIndependent_fderiv_pair_at_intersection_of_transverse g hg ht hz hd
      (by rwa [hInv j x hx]) (by rwa [hInv j x hx])
  · intro x i k hik hi hk heq
    have hBall : x ∈ S.position ⁻¹' Metric.sphere y s :=
      Metric.mem_sphere.mpr (by rw [dist_eq_norm]; exact (sq_eq_sq₀ (norm_nonneg _) hs).mp heq)
    rcases lt_or_gt_of_ne hik with h | h
    · exact disjoint_left.mp (hAway i k h) ⟨hi,hk⟩ hBall
    · exact disjoint_left.mp (hAway k i h) ⟨hk,hi⟩ hBall

/-- On the same selected low-curvature slices choose Gauss values
successively, with transverse pairs and no triple crossings. The joint
regular clipping sphere avoids every pair crossing. The original
curvature, arclength and projected seam covering bounds hold. -/
public theorem exists_normal_crossing_clipped_gauss_seams_on_selected_smallCurvature_slices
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
              (∀ i k, i < k → (L i).IsTransverseToValue ((S j).gaussTilt (e k) δ) (L k).value) ∧
              (∀ i k l, i < k → k < l → Disjoint
                ((S j).gaussTilt (e i) δ ⁻¹' {(L i).value} ∩
                  (S j).gaussTilt (e k) δ ⁻¹' {(L k).value})
                ((S j).gaussTilt (e l) δ ⁻¹' {(L l).value})) ∧
              (∀ i k, i < k → Disjoint
                ((S j).gaussTilt (e i) δ ⁻¹' {(L i).value} ∩
                  (S j).gaussTilt (e k) δ ⁻¹' {(L k).value})
                ((S j).position ⁻¹' Metric.sphere y (r*u))) ∧
              (∀ i k, i < k → ((S j).position ⁻¹' Metric.closedBall y (r*u) ∩
                ((S j).gaussTilt (e i) δ ⁻¹' {(L i).value} ∩
                  (S j).gaussTilt (e k) δ ⁻¹' {(L k).value})).Finite) ∧
              (∀ k v, v ∈ ((S j).charts k).target →
                ‖(S j).position ((S j).inverse k v) - y‖ ^ 2 = (r*u)^2 →
                fderiv ℝ (fun z ↦ ‖(S j).position ((S j).inverse k z) - y‖ ^ 2) v ≠ 0) ∧
              (∀ z ∈ (S j).position ⁻¹' Metric.sphere y (r*u), ∃ k, z ∈ ((S j).charts k).source ∧
                fderiv ℝ (ρ ∘ (S j).inverse k) ((S j).charts k z) ≠ 0) ∧
              (∀ i, ((S j).gaussTilt (e i) δ ⁻¹' {(L i).value} ∩
                (S j).position ⁻¹' Metric.sphere y (r*u)).Finite) ∧
              Finite (ConnectedComponents ↥((S j).position ⁻¹' Metric.ball y (r*u) ∩
                {z | ∀ i, (S j).gaussTilt (e i) δ z ≠ (L i).value})) ∧
              Finite (ConnectedComponents ↥((S j).position ⁻¹' Metric.closedBall y (r*u) ∩
                {z | ∀ i, (S j).gaussTilt (e i) δ z ≠ (L i).value})) ∧
              (∃ (d : ℕ) (U : Fin d → Set M),
                (∀ k, IsOpen (U k) ∧ IsConnected (U k) ∧
                  frontier (U k) ⊆ ((S j).position ⁻¹' Metric.sphere y (r*u)) ∪
                    ⋃ i, (S j).gaussTilt (e i) δ ⁻¹' {(L i).value}) ∧
                Pairwise (fun k l ↦ Disjoint (U k) (U l)) ∧
                (⋃ k, U k) = (S j).position ⁻¹' Metric.ball y (r*u) ∩
                  {z | ∀ i, (S j).gaussTilt (e i) δ z ≠ (L i).value}) ∧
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
  obtain ⟨N,e,he,hCover⟩ := exists_finite_gaussTiltScore_cover (E := E) hδ ha
  obtain ⟨r,hr,c,hc,hΛ,hLate⟩ :=
    exists_smallCurvature_material_neighborhood_with_quadratic_area S W Λ hV hA hΩ₀ hΩ hx hSmall
  refine ⟨N,e,he,hCover,r,hr,c,hc,hΛ,?_⟩
  filter_upwards [hLate] with j hj
  obtain ⟨hFixed,m,hm,hSub,hCurv,hArea,_⟩ := hj
  let y := (S j).position m
  let B := Metric.ball y (2*r)
  obtain ⟨L,hLevels,hCutReg,hPair,hTriple,hLength'⟩ :=
    (S j).exists_sequential_gaussTilt_levels_with_arclength_budget (hC3 j) e he hδ hab y (2*r)
  have hLength : (∑ i, (L i).arclength ((S j).position ⁻¹' B)) ≤
      ENNReal.ofReal ((N : ℝ) * (32 * Real.sqrt (Ω * (2*r)^2 * c.toReal) / (b - a))) := by
    have hCurvReal : (S j).curvatureEnergyMeasure.real B ≤ c.toReal :=
      ENNReal.toReal_mono (ne_of_lt (hc.trans_le le_top)) hCurv.le
    have hSq := Real.sqrt_le_sqrt (mul_le_mul hArea hCurvReal measureReal_nonneg (by positivity))
    exact hLength'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq (by norm_num))
        (sub_nonneg.mpr hab.le)) (Nat.cast_nonneg N)))
  have hf (i : Fin N) : Continuous ((S j).gaussTilt (e i) δ) :=
    (contDiff_gaussTiltScore (e i) hδ).continuous.comp
      (continuous_subtype_val.comp (S j).continuous_tangentPlane)
  have hC₁ (i : Fin N) (k : ℕ) :
      ContDiffOn ℝ 1 ((S j).gaussTilt (e i) δ ∘ (S j).inverse k) ((S j).charts k).target :=
    ((S j).contDiffOn_gaussTilt_comp_inverse (e i) hδ k (hC3 j k)).of_le (by norm_num)
  have hAnn : (S j).curvatureEnergyMeasure
      (Metric.ball y (2*r) \ Metric.closedBall y r) < c :=
    (measure_mono sdiff_subset).trans_lt hCurv
  have hAvoidAE := ae_restrict_of_ae (s := Ioo (1 : ℝ) 2)
    (ae_normalized_radius_avoids_level_pair_intersections L hC₁ hPair y hr)
  obtain ⟨u,hu,⟨hTrans,hAway,hRadSq⟩,atlas,q,arc,_,hRegular,hAtl,hChart,hArc,hSupport,hEnergy⟩ :=
    (S j).exists_regular_radial_boundary_curvature_lt_of_ae y hr
      ((ae_transverseToSphere_normalized L y hr).and
        (hAvoidAE.and ((S j).ae_sqRadius_regular_in_original_charts y hr))) hAnn
  have hFinitePair (i k : Fin N) (hik : i < k) :=
    (L i).finite_inter_compact_of_isTransverseToValue (hf i) (hf k) (hC₁ k) (hPair i k hik)
      ((S j).proper.isCompact_preimage (isCompact_closedBall y (r*u)))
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
  obtain ⟨hFinOpen,hFinClosed⟩ := finite_complements_of_normal_crossing_levels (S j) L hC₁
    hCutReg hPair hTriple y hrPos.le hAway hTrans hRadSq
  let A := (S j).position ⁻¹' Metric.ball y (r*u) ∩
    {z | ∀ i, (S j).gaussTilt (e i) δ z ≠ (L i).value}
  have hOpenAvoid : IsOpen {z | ∀ i, (S j).gaussTilt (e i) δ z ≠ (L i).value} := by
    rw [show {z | ∀ i, (S j).gaussTilt (e i) δ z ≠ (L i).value} =
      (⋂ i, {z | (S j).gaussTilt (e i) δ z ≠ (L i).value}) by ext z; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_ne_fun (hf i) continuous_const
  have hOpenA : IsOpen A := (Metric.isOpen_ball.preimage (S j).proper.continuous).inter hOpenAvoid
  have hBorder : frontier A ⊆ ((S j).position ⁻¹' Metric.sphere y (r*u)) ∪
      ⋃ i, (S j).gaussTilt (e i) δ ⁻¹' {(L i).value} := by
    intro z hz
    have hCl : closure A ⊆ (S j).position ⁻¹' Metric.closedBall y (r*u) :=
      closure_minimal (inter_subset_left.trans (preimage_mono Metric.ball_subset_closedBall))
        (Metric.isClosed_closedBall.preimage (S j).proper.continuous)
    by_cases hSphere : z ∈ (S j).position ⁻¹' Metric.sphere y (r*u)
    · exact Or.inl hSphere
    by_cases hLevel : z ∈ ⋃ i, (S j).gaussTilt (e i) δ ⁻¹' {(L i).value}
    · exact Or.inr hLevel
    have hInside : (S j).position z ∈ Metric.ball y (r*u) :=
      Metric.mem_ball.mpr (lt_of_le_of_ne (Metric.mem_closedBall.mp (hCl hz.1))
        (fun h ↦ hSphere (Metric.mem_sphere.mpr h)))
    have hOff : ∀ i, (S j).gaussTilt (e i) δ z ≠ (L i).value :=
      fun i hi ↦ hLevel (mem_iUnion.mpr ⟨i,hi⟩)
    exact False.elim (hz.2 (hOpenA.interior_eq.symm ▸ (show z ∈ A from ⟨hInside,hOff⟩)))
  let _ : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  obtain ⟨d,U,hRegions,hRegionsDisj,hRegionsCover⟩ :=
    exists_fin_connectedComponents_of_isOpen hOpenA hFinOpen
  refine ⟨hFixed,m,hm,hSub,hCurv,L,u,hLevels,hu,hTrans,hPair,hTriple,hAway,
    hFinitePair,hRadSq,hRegular,hBndry,hFinOpen,hFinClosed,
    ⟨d,U,fun k ↦ ⟨(hRegions k).1,(hRegions k).2.1,(hRegions k).2.2.trans hBorder⟩,
      hRegionsDisj,hRegionsCover⟩,hLength,⟨atlas,q,arc,hAtl,hChart,hArc,hSupport,hEnergy⟩,
    n,K,hK,hDisj,hunion,hDiamBudget,
    exists_disjoint_projected_disks (S j) K (fun i k ↦ (hK i k).1) hDiamBudget,?_⟩
  intro C hC hCne hOff
  obtain ⟨i,hi⟩ := (S j).exists_gaussTilt_label_of_preconnected_off_levels e hδ hCover
    (fun i ↦ (L i).value) (fun i ↦ (hLevels i).1.le) C hC hCne hOff
  exact ⟨i, fun z hz ↦ ⟨hi z hz, fun k hk ↦
    (S j).injective_fderiv_projection_of_gaussTilt_le (he i) hδ hTilt hk
      ((hi z hz).le.trans (hLevels i).2.le)⟩⟩

end LeanGeometry.Ilmanen1995
