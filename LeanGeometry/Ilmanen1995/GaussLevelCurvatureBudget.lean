module

public import LeanGeometry.Ilmanen1995.CurvatureControlledLevelLength
public import LeanGeometry.Ilmanen1995.MaterialGaussTilt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Fintype.EquivFin

/-! # Finite Gauss-level cuts with a shared curvature budget -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [SecondCountableTopology M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Compactness of the Grassmannian gives an ambient finite family of
reference two-frames whose strict tilt sublevel sets cover every tangent plane. -/
public theorem exists_finite_gaussTiltScore_cover {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) :
    ∃ (N : ℕ) (e : Fin N → Fin 2 → E),
      (∀ i, Orthonormal ℝ (e i)) ∧
      ∀ P : SurfacePlane E, ∃ i, gaussTiltScore (e i) δ P.val < a := by
  classical
  have hOwn (P : SurfacePlane E) : ∃ v : Fin 2 → E,
      Orthonormal ℝ v ∧ gaussTiltScore v δ P.val = 0 := by
    obtain ⟨U, hU, hP⟩ := P.property
    let b := (stdOrthonormalBasis ℝ U).reindex (finCongr hU)
    refine ⟨fun i ↦ (b i : E), Orthonormal.comp_linearIsometry b.orthonormal U.subtypeₗᵢ, ?_⟩
    apply (gaussTiltScore_eq_zero_iff _ hδ _).mpr
    intro i
    rw [← hP]
    exact U.starProjection_eq_self_iff.mpr (b i).property
  choose v hv hv0 using hOwn
  let V (P : SurfacePlane E) := {Q : SurfacePlane E | gaussTiltScore (v P) δ Q.val < a}
  have hOpen (P : SurfacePlane E) : IsOpen (V P) :=
    isOpen_lt ((contDiff_gaussTiltScore (v P) hδ).continuous.comp continuous_subtype_val) continuous_const
  have hTotal : (univ : Set (SurfacePlane E)) ⊆ ⋃ P, V P := by
    intro P _
    exact mem_iUnion.mpr ⟨P, by simpa only [V, mem_ofPred_eq, hv0] using ha⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hOpen hTotal
  refine ⟨t.card, fun i ↦ v (t.equivFin.symm i).val, fun i ↦ hv _, ?_⟩
  intro Q
  obtain ⟨P, hPt, hPQ⟩ := mem_iUnion₂.mp (ht (mem_univ Q))
  exact ⟨t.equivFin ⟨P,hPt⟩, by simpa only [V, mem_ofPred_eq, Equiv.symm_apply_apply] using hPQ⟩

namespace ProperImmersedSurfaceSlice

/-- Select a regular interface for each fixed reference frame from the same
observation ball. The sum of the material arclengths is controlled by its
area times its true quadratic curvature energy. -/
public theorem exists_gaussTilt_levels_with_arclength_budget
    (S : ProperImmersedSurfaceSlice M E)
    (hC3 : ∀ i, ContDiffOn ℝ 3 (S.position ∘ S.inverse i) (S.charts i).target)
    {N : ℕ} (e : Fin N → Fin 2 → E) (he : ∀ i, Orthonormal ℝ (e i))
    {δ a b : ℝ} (hδ : 0 < δ) (hab : a < b) (y : E) (r : ℝ) :
    ∃ L : ∀ i, RegularMaterialScalarLevel S (S.gaussTilt (e i) δ),
      (∀ i, (L i).value ∈ Ioo a b) ∧
      (∑ i, (L i).arclength (S.position ⁻¹' Metric.ball y r)) ≤ ENNReal.ofReal
        ((N : ℝ) * (32 * Real.sqrt (S.area.real (S.position ⁻¹' Metric.ball y r) *
          S.curvatureEnergyMeasure.real (Metric.ball y r)) / (b - a))) := by
  have hEach (i : Fin N) :=
    S.exists_regular_level_with_arclength_le (S.gaussTilt (e i) δ)
      (((contDiff_gaussTiltScore (e i) hδ).continuous.comp
        (continuous_subtype_val.comp S.continuous_tangentPlane)).measurable)
      (fun j ↦ S.contDiffOn_gaussTilt_comp_inverse (e i) hδ j (hC3 j))
      (K := 16) (by norm_num) ?_ y r hab
  case refine_1 =>
    intro j z hz
    have hx : S.inverse j z ∈ (S.charts j).source :=
      (S.inverse_eq j hz).symm ▸ (S.charts j).map_target hz
    have hRep : S.charts j (S.inverse j z) = z := by
      rw [S.inverse_eq j hz, (S.charts j).right_inv hz]
    have hBasis : frame = (⇑(Module.Basis.finTwoProd ℝ)) := by
      funext l
      fin_cases l <;> simp
    simpa only [hBasis, hRep] using S.norm_chartGradient_gaussTilt_le (e i) (he i).norm_eq_one hδ hx (hC3 j)
  choose L hValues hBounds using hEach
  refine ⟨L, hValues, ?_⟩
  let B := S.position ⁻¹' Metric.ball y r
  let C := 32 * Real.sqrt (S.area.real B * S.curvatureEnergyMeasure.real (Metric.ball y r)) / (b - a)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hBound (i : Fin N) : (L i).arclength B ≤ ENNReal.ofReal C := by
    simpa only [B, C, show (2 * 16 : ℝ) = 32 by norm_num] using hBounds i
  calc
    _ ≤ ∑ _i : Fin N, ENNReal.ofReal C := Finset.sum_le_sum fun i _ ↦ hBound i
    _ = ENNReal.ofReal ((N : ℝ) * C) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
      simp [nsmul_eq_mul]

omit [SecondCountableTopology M] [BorelSpace M] [Nonempty M] [MeasurableSpace E] [BorelSpace E] in
/-- On each nonempty preconnected part of the complement of the selected
levels, one fixed reference frame works everywhere. The proof uses connected
images under continuous tilt scores. -/
public theorem exists_gaussTilt_label_of_preconnected_off_levels
    (S : ProperImmersedSurfaceSlice M E) {N : ℕ} (e : Fin N → Fin 2 → E)
    {δ a : ℝ} (hδ : 0 < δ) (hCover : ∀ P : SurfacePlane E, ∃ i, gaussTiltScore (e i) δ P.val < a)
    (u : Fin N → ℝ) (hu : ∀ i, a ≤ u i) (C : Set M) (hC : IsPreconnected C) (hCne : C.Nonempty)
    (hAvoid : ∀ x ∈ C, ∀ i, S.gaussTilt (e i) δ x ≠ u i) :
    ∃ i, ∀ x ∈ C, S.gaussTilt (e i) δ x < u i := by
  obtain ⟨x₀, hx₀⟩ := hCne
  obtain ⟨i, hi⟩ := hCover (S.tangentPlane x₀)
  let f := S.gaussTilt (e i) δ
  have hf : Continuous f := (contDiff_gaussTiltScore (e i) hδ).continuous.comp
    (continuous_subtype_val.comp S.continuous_tangentPlane)
  have hBelow : f x₀ < u i := hi.trans_le (hu i)
  refine ⟨i, fun x hx ↦ ?_⟩
  by_contra! hAbove
  have hConnected := (hC.image f hf.continuousOn).ordConnected
  have hIn : u i ∈ f '' C :=
    hConnected.out (mem_image_of_mem _ hx₀) (mem_image_of_mem _ hx) ⟨hBelow.le, hAbove⟩
  obtain ⟨z, hz, heq⟩ := hIn
  exact hAvoid z hz i heq

omit [SecondCountableTopology M] [BorelSpace M] [Nonempty M] [MeasurableSpace E] [BorelSpace E] in
/-- Below the indicated score threshold, orthogonal projection onto the
reference plane has injective derivative in the actual material chart. -/
public theorem injective_fderiv_projection_of_gaussTilt_le
    (S : ProperImmersedSurfaceSlice M E) {e : Fin 2 → E} (he : Orthonormal ℝ e)
    {δ b : ℝ} (hδ : 0 < δ) (hb : 2 * Real.sqrt (b ^ 2 + 2 * δ * b) < 1)
    {i : ℕ} {x : M} (hx : x ∈ (S.charts i).source) (hTilt : S.gaussTilt e δ x ≤ b) :
    let U := Submodule.span ℝ (range e)
    Injective (fderiv ℝ (U.orthogonalProjectionOnto ∘ (S.position ∘ S.inverse i))
      (S.charts i x)) := by
  let U := Submodule.span ℝ (range e)
  let D := fderiv ℝ (S.position ∘ S.inverse i) (S.charts i x)
  let T := LinearMap.range D.toLinearMap
  let r := S.gaussTilt e δ x
  have hr : 0 ≤ r := by
    change 0 ≤ Real.sqrt (δ ^ 2 + ∑ j, ‖(S.tangentPlane x).val (e j) - e j‖ ^ 2) - δ
    exact sub_nonneg.mpr (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right
      (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)))
  have hRaw : 2 * Real.sqrt (r ^ 2 + 2 * δ * r) < 1 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by gcongr)) (by norm_num)).trans_lt hb
  have hProj : (S.tangentPlane x).val = T.starProjection :=
    S.tangentPlane_val_eq_chart_range_starProjection hx
  have hScore : gaussTiltScore e δ T.starProjection = r := by
    change gaussTiltScore e δ T.starProjection = gaussTiltScore e δ (S.tangentPlane x).val
    rw [hProj]
  have hDI : Injective D := by
    have hBasis : frame = (⇑(Module.Basis.finTwoProd ℝ)) := by
      funext l
      fin_cases l <;> simp
    exact LinearMap.injective_of_linearIndependent (f := D.toLinearMap)
      (by rw [hBasis, (Module.Basis.finTwoProd ℝ).span_eq])
      (S.frameIndependent i (S.charts i x) ((S.charts i).map_source hx))
  let P : U →ₗ[ℝ] T := T.orthogonalProjectionOnto.toLinearMap.comp U.subtype
  have hPI : Injective P := by
    apply (LinearMap.ker_eq_bot).mp
    refine bot_unique ?_
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hv0 : T.starProjection (v : E) = 0 := congrArg Subtype.val hv
    have hNorm := norm_sub_apply_le_of_gaussTiltScore_eq he hδ hr T.starProjection hScore v.property
    rw [hv0, zero_sub, norm_neg] at hNorm
    have hV : ‖(v : E)‖ = 0 := by
      by_contra hne
      exact (mul_lt_of_lt_one_left (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) hRaw).not_ge hNorm
    rw [Submodule.mem_bot]
    exact Subtype.ext (norm_eq_zero.mp hV)
  have hDimU : Module.finrank ℝ U = 2 := by
    simp only [U, finrank_span_eq_card he.linearIndependent, Fintype.card_fin]
  have hDimT : Module.finrank ℝ T = 2 := by
    rw [LinearMap.finrank_range_of_inj hDI]
    simp [Module.finrank_prod]
  have hPS : Surjective P :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hDimU.trans hDimT.symm)).mp hPI
  have hDer := ((U.orthogonalProjectionOnto.hasFDerivAt).comp (S.charts i x)
    ((((S.smooth i) _ ((S.charts i).map_source hx)).contDiffAt
      ((S.charts i).open_target.mem_nhds ((S.charts i).map_source hx))).differentiableAt
        (by norm_num)).hasFDerivAt).fderiv
  change Injective _
  rw [hDer]
  change Injective (U.orthogonalProjectionOnto.toLinearMap.comp D.toLinearMap)
  apply LinearMap.ker_eq_bot.mp
  refine bot_unique ?_
  intro w hw
  rw [LinearMap.mem_ker] at hw
  have hUw : U.starProjection (D w) = 0 := congrArg Subtype.val hw
  let v : T := ⟨D w, ⟨w,rfl⟩⟩
  obtain ⟨u, hu⟩ := hPS v
  have hTv : T.starProjection (u : E) = D w := congrArg Subtype.val hu
  have hww : ⟪D w, D w⟫_ℝ = 0 := calc
    _ = ⟪T.starProjection (u : E), D w⟫_ℝ := by rw [hTv]
    _ = ⟪(u : E), T.starProjection (D w)⟫_ℝ := T.inner_starProjection_left_eq_right _ _
    _ = ⟪U.starProjection (u : E), D w⟫_ℝ := by
      rw [T.starProjection_eq_self_iff.mpr v.property, U.starProjection_eq_self_iff.mpr u.property]
    _ = ⟪(u : E), U.starProjection (D w)⟫_ℝ := U.inner_starProjection_left_eq_right _ _
    _ = 0 := by rw [hUw, inner_zero_right]
  rw [Submodule.mem_bot]
  exact hDI (by simpa only [inner_self_eq_zero, map_zero] using hww)

end ProperImmersedSurfaceSlice

/-- Away from a large curvature atom of the selected blow-up sequence there
are finite low-tilt cuts on all sufficiently late slices, at the same
recentered ball and without selecting another subsequence. The ambient
reference family works on every slice. -/
public theorem exists_gaussTilt_cuts_on_selected_smallCurvature_slices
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
            (let B := Metric.ball ((S j).position m) (2*r)
             B ⊆ Metric.closedBall x (3*r) ∧ (S j).curvatureEnergyMeasure B < c ∧
               ∃ L : ∀ i, RegularMaterialScalarLevel (S j) ((S j).gaussTilt (e i) δ),
                 (∀ i, (L i).value ∈ Ioo a b) ∧
                 (∑ i, (L i).arclength ((S j).position ⁻¹' B)) ≤ ENNReal.ofReal
                   ((N : ℝ) * (32 * Real.sqrt (Ω * (2*r)^2 * c.toReal) / (b - a))) ∧
                 ∀ C : Set M, IsPreconnected C → C.Nonempty →
                   (∀ z ∈ C, ∀ i, (S j).gaussTilt (e i) δ z ≠ (L i).value) →
                   ∃ i, ∀ z ∈ C, (S j).gaussTilt (e i) δ z < (L i).value ∧
                     ∀ k, z ∈ ((S j).charts k).source →
                       Injective (fderiv ℝ
                         ((Submodule.span ℝ (range (e i))).orthogonalProjectionOnto ∘
                           ((S j).position ∘ (S j).inverse k)) ((S j).charts k z))) := by
  obtain ⟨N, e, he, hCover⟩ := exists_finite_gaussTiltScore_cover (E := E) hδ ha
  obtain ⟨r, hr, c, hc, hBound, hEv⟩ :=
    exists_smallCurvature_material_neighborhood_with_quadratic_area S W Λ hV hA hΩ₀ hΩ hx hSmall
  refine ⟨N, e, he, hCover, r, hr, c, hc, hBound, ?_⟩
  filter_upwards [hEv] with j hj
  obtain ⟨hCurvFixed, m, hm, hSub, hCurv, hArea, _⟩ := hj
  let y := (S j).position m
  let B := Metric.ball y (2*r)
  obtain ⟨L, hLevels, hLengths⟩ :=
    (S j).exists_gaussTilt_levels_with_arclength_budget (hC3 j) e he hδ hab y (2*r)
  have hCurvReal : (S j).curvatureEnergyMeasure.real B ≤ c.toReal :=
    ENNReal.toReal_mono (ne_of_lt (hc.trans_le le_top)) hCurv.le
  have hSq :
      Real.sqrt ((S j).area.real ((S j).position ⁻¹' B) * (S j).curvatureEnergyMeasure.real B) ≤
        Real.sqrt (Ω * (2*r)^2 * c.toReal) :=
    Real.sqrt_le_sqrt (mul_le_mul hArea hCurvReal measureReal_nonneg (by positivity))
  refine ⟨hCurvFixed, m, hm, hSub, hCurv, L, hLevels, hLengths.trans ?_, ?_⟩
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq (by norm_num))
        (sub_nonneg.mpr hab.le)) (Nat.cast_nonneg N))
  · intro C hC hCne hAvoid
    obtain ⟨i, hi⟩ := (S j).exists_gaussTilt_label_of_preconnected_off_levels e hδ hCover
      (fun i ↦ (L i).value) (fun i ↦ (hLevels i).1.le) C hC hCne hAvoid
    exact ⟨i, fun z hz ↦ ⟨hi z hz, fun k hk ↦
      (S j).injective_fderiv_projection_of_gaussTilt_le (he i) hδ hTilt hk
        ((hi z hz).le.trans (hLevels i).2.le)⟩⟩

end LeanGeometry.Ilmanen1995
