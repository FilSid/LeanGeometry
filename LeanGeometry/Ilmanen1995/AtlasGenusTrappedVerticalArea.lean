module

public import LeanGeometry.Ilmanen1995.RegularMaterialScalarLevel
public import LeanGeometry.Ilmanen1995.GaussLevelCurvatureBudget
public import LeanGeometry.Ilmanen1995.AtlasGenusLocalNormalLift
import LeanGeometry.Ilmanen1995.SeamArclengthDiameter
import LeanGeometry.Ilmanen1995.MaterialProjectionCounting
import LeanGeometry.Ilmanen1995.NativeLocalProjectionChart
import LeanGeometry.Ilmanen1995.MaterialProjectionAreaBudget
import LeanGeometry.Ilmanen1995.OpenPatchProjectionCover
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Trapped area under a regular Gauss-tilt level via vertical exit lifts

For an open low-tilt patch `W` whose projection into the reference plane `P₀` lies inside a finite
pairwise-disjoint union of closed seam disks, every point of `W` lifts along a vertical line in `P₀`
to a unique exit point on `frontier W` lying at distance at most `2 * S_tot` vertically. Integrating
the fiber count by Tonelli against the induced arclength of the regular Gauss-tilt level yields an
arbitrary-dimension trapped-area bound and deduces single-sheet multiplicity on `U_low`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

local notation "Plane" => ℝ × ℝ

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Orthonormal coordinate equivalence between the span of an orthonormal 2-frame and `ℂ`. -/
private noncomputable def spanLinearIsometryEquivComplex
    {e₀ : Fin 2 → E} (he₀ : Orthonormal ℝ e₀) :
    Submodule.span ℝ (range e₀) ≃ₗᵢ[ℝ] ℂ := by
  let P₀ := Submodule.span ℝ (range e₀)
  let v : Fin 2 → P₀ := fun i ↦ ⟨e₀ i, Submodule.subset_span (mem_range_self i)⟩
  have hv : Orthonormal ℝ v := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · exact he₀.1 i
    · exact he₀.2 hij
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ P₀ := by
    rw [finrank_span_eq_card he₀.linearIndependent]
  let b := basisOfOrthonormalOfCardEqFinrank hv hcard
  have hb : Orthonormal ℝ b := by
    rw [coe_basisOfOrthonormalOfCardEqFinrank hv hcard]
    exact hv
  exact (b.toOrthonormalBasis hb).repr.trans Complex.orthonormalBasisOneI.repr.symm

/-- Numerical smallness of the tilt threshold `δ = 1/256`, `b = 1/64`. -/
private theorem tilt_threshold_le_half :
    2 * Real.sqrt ((1 / 64 : ℝ) ^ 2 + 2 * (1 / 256 : ℝ) * (1 / 64 : ℝ)) ≤ 1 / 2 := by
  have h1 : (1 / 64 : ℝ) ^ 2 + 2 * (1 / 256 : ℝ) * (1 / 64 : ℝ) ≤ (1 / 4 : ℝ) ^ 2 := by norm_num
  have h2 : Real.sqrt ((1 / 64 : ℝ) ^ 2 + 2 * (1 / 256 : ℝ) * (1 / 64 : ℝ)) ≤ 1 / 4 := by
    calc Real.sqrt ((1 / 64 : ℝ) ^ 2 + 2 * (1 / 256 : ℝ) * (1 / 64 : ℝ))
        ≤ Real.sqrt ((1 / 4 : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 1 / 4 := Real.sqrt_sq (by norm_num)
  linarith

private theorem tilt_threshold_lt_one :
    2 * Real.sqrt ((1 / 64 : ℝ) ^ 2 + 2 * (1 / 256 : ℝ) * (1 / 64 : ℝ)) < 1 :=
  lt_of_le_of_lt tilt_threshold_le_half (by norm_num)

/-- A 2-plane whose tilt score relative to an orthonormal 2-frame is at most `1/64` projects onto
that reference 2-plane with intrinsic Jacobian at least `1/4`. -/
private theorem quarter_le_tangentProjectionJacobian_of_gaussTiltScore_le
    {e₀ : Fin 2 → E} (he₀ : Orthonormal ℝ e₀) {T : Submodule ℝ E}
    (hDimT : Module.finrank ℝ T = 2)
    (hScore : gaussTiltScore e₀ (1 / 256) T.starProjection ≤ 1 / 64) :
    (1 / 4 : ℝ) ≤ tangentProjectionJacobian (Submodule.span ℝ (range e₀)) T := by
  let P₀ := Submodule.span ℝ (range e₀)
  let δ : ℝ := 1 / 256
  let r : ℝ := gaussTiltScore e₀ δ T.starProjection
  have hδ : 0 < δ := by dsimp [δ]; norm_num
  have hr_nn : 0 ≤ r := by
    change 0 ≤ Real.sqrt (δ ^ 2 + ∑ j, ‖T.starProjection (e₀ j) - e₀ j‖ ^ 2) - δ
    exact sub_nonneg.mpr (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right
      (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)))
  have hη : 2 * Real.sqrt (r ^ 2 + 2 * δ * r) ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)).trans
      tilt_threshold_le_half
    change r ^ 2 + 2 * δ * r ≤ (1 / 64 : ℝ) ^ 2 + 2 * δ * (1 / 64 : ℝ)
    nlinarith [hScore, hr_nn, hδ]
  let Q : P₀ →ₗ[ℝ] T := T.orthogonalProjectionOnto.toLinearMap.comp P₀.subtype
  have hQ_norm (v : P₀) : (1 / 2 : ℝ) * ‖(v : E)‖ ≤ ‖(Q v : E)‖ := by
    have hsub := norm_sub_apply_le_of_gaussTiltScore_eq he₀ hδ hr_nn T.starProjection rfl v.property
    have hsub' : ‖T.starProjection (v : E) - (v : E)‖ ≤ (1 / 2 : ℝ) * ‖(v : E)‖ :=
      hsub.trans (mul_le_mul_of_nonneg_right hη (norm_nonneg _))
    have htri := norm_sub_norm_le (v : E) (T.starProjection (v : E))
    rw [norm_sub_rev] at htri
    change (1 / 2 : ℝ) * ‖(v : E)‖ ≤ ‖T.starProjection (v : E)‖
    linarith
  have hQI : Injective Q := by
    apply LinearMap.ker_eq_bot.mp
    refine bot_unique ?_
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have h0 : ‖(Q v : E)‖ = 0 := by simp [hv]
    have hvn : ‖(v : E)‖ ≤ 0 := by linarith [hQ_norm v]
    rw [Submodule.mem_bot]
    exact Subtype.ext (norm_eq_zero.mp (le_antisymm hvn (norm_nonneg _)))
  have hDimP : Module.finrank ℝ P₀ = 2 := by
    simp only [P₀, finrank_span_eq_card he₀.linearIndependent, Fintype.card_fin]
  have hQS : Surjective Q :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hDimP.trans hDimT.symm)).mp hQI
  have hlow (w : T) : (1 / 2 : ℝ) * ‖(w : E)‖ ≤ ‖P₀.orthogonalProjectionOnto (w : E)‖ := by
    obtain ⟨v, hv⟩ := hQS w
    have hTv : T.starProjection (v : E) = (w : E) := congrArg Subtype.val hv
    have hv_le : ‖(v : E)‖ ≤ 2 * ‖(w : E)‖ := by
      have := hQ_norm v
      rw [hv] at this
      linarith
    have hsq : ‖(w : E)‖ ^ 2 ≤ ‖(v : E)‖ * ‖P₀.starProjection (w : E)‖ := by
      calc ‖(w : E)‖ ^ 2
          = ⟪(w : E), (w : E)⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪T.starProjection (v : E), (w : E)⟫_ℝ := by rw [hTv]
        _ = ⟪(v : E), T.starProjection (w : E)⟫_ℝ := T.inner_starProjection_left_eq_right _ _
        _ = ⟪(v : E), (w : E)⟫_ℝ := by rw [T.starProjection_eq_self_iff.mpr w.property]
        _ = ⟪P₀.starProjection (v : E), (w : E)⟫_ℝ := by
              rw [P₀.starProjection_eq_self_iff.mpr v.property]
        _ = ⟪(v : E), P₀.starProjection (w : E)⟫_ℝ := P₀.inner_starProjection_left_eq_right _ _
        _ ≤ ‖(v : E)‖ * ‖P₀.starProjection (w : E)‖ := real_inner_le_norm _ _
    have hmul : ‖(w : E)‖ ^ 2 ≤ 2 * ‖(w : E)‖ * ‖P₀.starProjection (w : E)‖ :=
      hsq.trans (mul_le_mul_of_nonneg_right hv_le (norm_nonneg _))
    change (1 / 2 : ℝ) * ‖(w : E)‖ ≤ ‖P₀.starProjection (w : E)‖
    by_cases hw : ‖(w : E)‖ = 0
    · rw [hw, mul_zero]; exact norm_nonneg _
    · have hw_pos : 0 < ‖(w : E)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
      nlinarith
  let _ : MeasurableSpace T := borel T
  let _ : BorelSpace T := ⟨rfl⟩
  let _ : MeasurableSpace P₀ := borel P₀
  let _ : BorelSpace P₀ := ⟨rfl⟩
  let L := P₀.orthogonalProjectionOnto.toLinearMap.domRestrict T
  have hal : AntilipschitzWith 1 ((2 : ℝ) • L) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro u v
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub, LinearMap.smul_apply,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := hlow (u - v)
    change ‖((u - v : T) : E)‖ ≤ 2 * ‖P₀.orthogonalProjectionOnto ((u - v : T) : E)‖
    linarith
  let B := Metric.ball (0 : T) 1
  let μ : Measure T := μH[(Module.finrank ℝ T : ℝ)]
  have hp : 0 < μ B := Metric.isOpen_ball.measure_pos μ ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hb := hal.le_hausdorffMeasure_image
    (show (0 : ℝ) ≤ (Module.finrank ℝ T : ℝ) by positivity) B
  rw [LinearMap.hausdorffMeasure_image, ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hb
  have hl := (ENNReal.mul_le_mul_iff_left hp.ne'
    (measure_ball_ne_top (μ := μ) (x := 0) (r := 1))).mp ((one_mul (μ B)).le.trans hb)
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (LinearMap.normDet_nonneg _),
    LinearMap.normDet_smul, hDimT, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hl
  change (1 / 4 : ℝ) ≤ L.normDet
  linarith

/-- A preconnected set contained in a finite pairwise-disjoint union of closed balls lies in a
single closed ball from the family. -/
private theorem subset_single_closedBall_of_isPreconnected
    {P ι : Type*} [PseudoMetricSpace P]
    {C : Set P} (hC : IsPreconnected C) (hCne : C.Nonempty)
    (t : Finset ι) (p : ι → P) (d : ι → ℝ)
    (hpw : ∀ v ∈ t, ∀ w ∈ t, v ≠ w →
      Disjoint (Metric.closedBall (p v) (d v)) (Metric.closedBall (p w) (d w)))
    (hsub : C ⊆ ⋃ v ∈ t, Metric.closedBall (p v) (d v)) :
    ∃ v ∈ t, C ⊆ Metric.closedBall (p v) (d v) := by
  classical
  obtain ⟨a, ha⟩ := hCne
  obtain ⟨v, hv, hav⟩ := mem_iUnion₂.mp (hsub ha)
  refine ⟨v, hv, ?_⟩
  let A₁ : Set P := Metric.closedBall (p v) (d v)
  let A₂ : Set P := ⋃ w ∈ t.erase v, Metric.closedBall (p w) (d w)
  have hA₁ : IsClosed A₁ := Metric.isClosed_closedBall
  have hA₂ : IsClosed A₂ := isClosed_biUnion_finset fun _ _ ↦ Metric.isClosed_closedBall
  have hcov : C ⊆ A₁ ∪ A₂ := by
    intro x hx
    obtain ⟨w, hwt, hxw⟩ := mem_iUnion₂.mp (hsub hx)
    by_cases hvw : w = v
    · exact Or.inl (by dsimp only [A₁]; rwa [← hvw])
    · exact Or.inr (mem_iUnion₂.mpr ⟨w, Finset.mem_erase.mpr ⟨hvw, hwt⟩, hxw⟩)
  have hdisj : Disjoint (C ∩ A₁) (C ∩ A₂) := by
    refine disjoint_left.mpr fun x ⟨_, hx1⟩ ⟨_, hx2⟩ ↦ ?_
    obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.mp hx2
    obtain ⟨hne, hwt⟩ := Finset.mem_erase.mp hw
    exact disjoint_left.mp (hpw v hv w hwt hne.symm) hx1 hxw
  by_contra hnot
  obtain ⟨b, hbC, hb1⟩ := not_subset.mp hnot
  have hb2 : b ∈ A₂ := (hcov hbC).resolve_left hb1
  have hne_both : (C ∩ (A₁ᶜ)).Nonempty := ⟨b, hbC, hb1⟩
  have hne_one : (C ∩ (A₂ᶜ)).Nonempty :=
    ⟨a, ha, fun ha2 ↦ disjoint_left.mp hdisj ⟨ha, hav⟩ ⟨ha, ha2⟩⟩
  obtain ⟨x, hxC, hx2c, hx1c⟩ :=
    hC (A₂ᶜ) (A₁ᶜ) hA₂.isOpen_compl hA₁.isOpen_compl
      (fun x hx ↦ by
        rcases hcov hx with h1 | h2
        · exact Or.inl fun h2' ↦ disjoint_left.mp hdisj ⟨hx, h1⟩ ⟨hx, h2'⟩
        · exact Or.inr fun h1' ↦ disjoint_left.mp hdisj ⟨hx, h1'⟩ ⟨hx, h2⟩)
      hne_one hne_both
  rcases hcov hxC with h1 | h2
  · exact hx1c h1
  · exact hx2c h2

/-- Uniqueness of continuous lifts along a map that has local homeomorphisms on an open set. -/
private theorem eqOn_lift_of_local_homeo
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {f_C : M → ℂ} {U_reg : Set M}
    (hLoc : ∀ z ∈ U_reg, ∃ e : OpenPartialHomeomorph M ℂ,
      z ∈ e.source ∧ e.source ⊆ U_reg ∧ EqOn e f_C e.source)
    {I : Set ℝ} (hI : IsPreconnected I)
    {γ₁ γ₂ : ℝ → M} (hc₁ : ContinuousOn γ₁ I) (hc₂ : ContinuousOn γ₂ I)
    (hm₁ : MapsTo γ₁ I U_reg) (_hm₂ : MapsTo γ₂ I U_reg)
    (hf : ∀ u ∈ I, f_C (γ₁ u) = f_C (γ₂ u))
    {u₀ : ℝ} (hu₀ : u₀ ∈ I) (heq₀ : γ₁ u₀ = γ₂ u₀) :
    EqOn γ₁ γ₂ I := by
  let S_eq : Set I := {u : I | γ₁ u.val = γ₂ u.val}
  have hS_closed : IsClosed S_eq :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hc₁)
      (continuousOn_iff_continuous_domRestrict.mp hc₂)
  have hS_open : IsOpen S_eq := by
    rw [isOpen_iff_forall_mem_open]
    intro u hu
    obtain ⟨e, hz, _, heq⟩ := hLoc (γ₁ u.val) (hm₁ u.property)
    have hz₂ : γ₂ u.val ∈ e.source := hu ▸ hz
    let V : Set I := ((I.domRestrict γ₁) ⁻¹' e.source) ∩ ((I.domRestrict γ₂) ⁻¹' e.source)
    have hV_open : IsOpen V :=
      (e.open_source.preimage (continuousOn_iff_continuous_domRestrict.mp hc₁)).inter
        (e.open_source.preimage (continuousOn_iff_continuous_domRestrict.mp hc₂))
    refine ⟨V, ?_, hV_open, ⟨hz, hz₂⟩⟩
    intro v ⟨hv1, hv2⟩
    exact e.injOn hv1 hv2 ((heq hv1).trans ((hf v.val v.property).trans (heq hv2).symm))
  let _ : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hI
  have hclopen : IsClopen S_eq := ⟨hS_closed, hS_open⟩
  have huniv : S_eq = univ :=
    hclopen.eq_univ ⟨⟨u₀, hu₀⟩, heq₀⟩
  intro u hu
  have : (⟨u, hu⟩ : I) ∈ S_eq := huniv.symm ▸ mem_univ _
  exact this

/-- Every point `z ∈ U_reg` has a local homeomorphism restriction of `b_iso ∘ π₀ ∘ S.position`
whose source lies inside `U_reg`. -/
private theorem exists_local_homeo_complex_proj
    {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    (S : ProperImmersedSurfaceSlice M E) {e₀ : Fin 2 → E} (he₀ : Orthonormal ℝ e₀)
    {U_reg : Set M} (hU_open : IsOpen U_reg)
    (hU_tilt : ∀ z ∈ U_reg, S.gaussTilt e₀ (1 / 256) z ≤ 1 / 64)
    {z : M} (hz : z ∈ U_reg) :
    let P₀ := Submodule.span ℝ (range e₀)
    let b_iso := spanLinearIsometryEquivComplex he₀
    let f_C : M → ℂ := fun x ↦ b_iso (P₀.orthogonalProjectionOnto (S.position x))
    ∃ e : OpenPartialHomeomorph M ℂ, z ∈ e.source ∧ e.source ⊆ U_reg ∧ EqOn e f_C e.source := by
  intro P₀ b_iso f_C
  obtain ⟨i, hi⟩ := S.cover z
  let π_C : E →L[ℝ] ℂ :=
    b_iso.toContinuousLinearEquiv.toContinuousLinearMap.comp P₀.orthogonalProjectionOnto
  have hD₀ : Injective (fderiv ℝ (P₀.orthogonalProjectionOnto ∘ (S.position ∘ S.inverse i))
      (S.charts i z)) :=
    S.injective_fderiv_projection_of_gaussTilt_le he₀ (by norm_num) tilt_threshold_lt_one hi
      (hU_tilt z hz)
  have hF_diff : DifferentiableAt ℝ (S.position ∘ S.inverse i) (S.charts i z) :=
    ((S.smooth i).contDiffAt ((S.charts i).open_target.mem_nhds ((S.charts i).map_source hi))).differentiableAt
      (by norm_num)
  have hD_P₀ : fderiv ℝ (P₀.orthogonalProjectionOnto ∘ (S.position ∘ S.inverse i)) (S.charts i z) =
      P₀.orthogonalProjectionOnto.comp (fderiv ℝ (S.position ∘ S.inverse i) (S.charts i z)) :=
    (P₀.orthogonalProjectionOnto.hasFDerivAt.comp (S.charts i z) hF_diff.hasFDerivAt).fderiv
  have hD_C : fderiv ℝ (π_C ∘ (S.position ∘ S.inverse i)) (S.charts i z) =
      b_iso.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (P₀.orthogonalProjectionOnto ∘ (S.position ∘ S.inverse i)) (S.charts i z)) := by
    rw [hD_P₀]
    exact (π_C.hasFDerivAt.comp (S.charts i z) hF_diff.hasFDerivAt).fderiv
  have hDC : Injective (fderiv ℝ (π_C ∘ (S.position ∘ S.inverse i)) (S.charts i z)) := by
    rw [hD_C]
    exact b_iso.injective.comp hD₀
  obtain ⟨e, hze, he_sub, _, he_eq, _, _⟩ :=
    S.exists_local_C2_projection_chart π_C Complex.finrank_real_complex hU_open isOpen_univ
      hz (mem_univ _) hi hDC
  exact ⟨e, hze, he_sub.trans inter_subset_left, he_eq⟩

/-- Vertical fiber integral bound against the induced arclength of a regular scalar level. -/
private theorem lintegral_re_fiber_card_frontier_le_arclength
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    (S : ProperImmersedSurfaceSlice M E) {f : M → ℝ}
    (L₀ : RegularMaterialScalarLevel S f)
    {P₀ : Submodule ℝ E} (b_iso : P₀ ≃ₗᵢ[ℝ] ℂ)
    {F : Set M} (hF_meas : MeasurableSet F) (hF_sub : F ⊆ f ⁻¹' {L₀.value}) :
    let f_C : M → ℂ := fun x ↦ b_iso (P₀.orthogonalProjectionOnto (S.position x))
    let A (k : ℕ) := F ∩ disjointed (fun j ↦ (L₀.charts j).source) k
    (∀ k, AEMeasurable (fun t : ℝ ↦ (ENat.card ↥{z ∈ A k | (f_C z).re = t} : ℝ≥0∞)) volume) ∧
      (∀ k, (∫⁻ t : ℝ, (ENat.card ↥{z ∈ A k | (f_C z).re = t} : ℝ≥0∞)) ≤ L₀.arclength (A k)) ∧
      (⋃ k, A k) = F ∧ Pairwise (Disjoint on A) := by
  intro f_C A
  let r₀ := L₀.value
  let U (k : ℕ) := (L₀.charts k).source
  let W (k : ℕ) := {τ : ℝ | (r₀, τ) ∈ (L₀.charts k).target}
  let p (k : ℕ) (τ : ℝ) := L₀.inverse k (r₀, τ)
  let B (k : ℕ) := (p k) ⁻¹' (A k) ∩ W k
  let q : E →L[ℝ] ℝ :=
    Complex.reCLM.comp (b_iso.toContinuousLinearEquiv.toContinuousLinearMap.comp
      P₀.orthogonalProjectionOnto)
  have hq_norm : ‖q‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound q zero_le_one fun v ↦ ?_
    rw [one_mul]
    calc ‖q v‖ = |(b_iso (P₀.orthogonalProjectionOnto v)).re| := rfl
      _ ≤ ‖b_iso (P₀.orthogonalProjectionOnto v)‖ := Complex.abs_re_le_norm _
      _ = ‖P₀.orthogonalProjectionOnto v‖ := b_iso.norm_map _
      _ ≤ ‖v‖ := P₀.norm_orthogonalProjectionOnto_apply_le v
  have hU_meas (k : ℕ) : MeasurableSet (U k) := (L₀.charts k).open_source.measurableSet
  have hA_meas (k : ℕ) : MeasurableSet (A k) := hF_meas.inter (MeasurableSet.disjointed hU_meas k)
  have hA_sub (k : ℕ) : A k ⊆ U k := inter_subset_right.trans (disjointed_subset U k)
  have hDisj : Pairwise (Disjoint on A) :=
    pairwise_disjoint_mono (disjoint_disjointed U) (fun _ ↦ inter_subset_right)
  have hAll : (⋃ k, A k) = F := by
    dsimp only [A]
    rw [← inter_iUnion, iUnion_disjointed, inter_eq_left.mpr (hF_sub.trans L₀.full_regular_level)]
  have hIn : Continuous (fun τ : ℝ ↦ (r₀, τ)) := continuous_const.prodMk continuous_id
  have hW_open (k : ℕ) : IsOpen (W k) := (L₀.charts k).open_target.preimage hIn
  have hp_meas (k : ℕ) : Measurable (p k) := (L₀.product_charts k).1.comp hIn.measurable
  have hB_meas (k : ℕ) : MeasurableSet (B k) :=
    (hp_meas k (hA_meas k)).inter (hW_open k).measurableSet
  have hS_smooth (k : ℕ) : ContDiffOn ℝ 1 (S.position ∘ p k) (W k) :=
    (L₀.position_smooth k).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h ↦ h)
  have hh_smooth (k : ℕ) : ContDiffOn ℝ 1 (q ∘ S.position ∘ p k) (W k) :=
    q.contDiff.contDiffOn.comp (hS_smooth k) (fun _ _ ↦ mem_univ _)
  have hCard (k : ℕ) (t : ℝ) :
      ENat.card ↥{τ ∈ B k | (q ∘ S.position ∘ p k) τ = t} =
        ENat.card ↥{z ∈ A k | (f_C z).re = t} := by
    let e : ↥{τ ∈ B k | (q ∘ S.position ∘ p k) τ = t} ≃ ↥{z ∈ A k | (f_C z).re = t} :=
      { toFun := fun τ ↦ ⟨p k τ.val, τ.property.1.1, τ.property.2⟩
        invFun := fun z ↦
          let coord := L₀.charts k z.val
          have hsrc : z.val ∈ U k := hA_sub k z.property.1
          have htgt : coord ∈ (L₀.charts k).target := (L₀.charts k).map_source hsrc
          have hfst : coord.1 = r₀ := ((L₀.product_charts k).2.2 hsrc).trans (hF_sub z.property.1.1)
          have hpair : (r₀, coord.2) = coord := Prod.ext hfst.symm rfl
          have hinv : p k coord.2 = z.val := by
            dsimp only [p]
            rw [hpair, (L₀.product_charts k).2.1 htgt, (L₀.charts k).left_inv hsrc]
          ⟨coord.2, ⟨by rw [mem_preimage, hinv]; exact z.property.1,
            by change (r₀, coord.2) ∈ (L₀.charts k).target; exact hpair.symm ▸ htgt⟩,
            by change (f_C (p k coord.2)).re = t; rw [hinv]; exact z.property.2⟩
        left_inv := fun τ ↦ Subtype.ext (by
          change (L₀.charts k (L₀.inverse k (r₀, τ.val))).2 = τ.val
          rw [(L₀.product_charts k).2.1 τ.property.1.2, (L₀.charts k).right_inv τ.property.1.2])
        right_inv := fun z ↦ Subtype.ext (by
          have hsrc : z.val ∈ U k := hA_sub k z.property.1
          have htgt : L₀.charts k z.val ∈ (L₀.charts k).target := (L₀.charts k).map_source hsrc
          have hfst : (L₀.charts k z.val).1 = r₀ :=
            ((L₀.product_charts k).2.2 hsrc).trans (hF_sub z.property.1.1)
          have hpair : (r₀, (L₀.charts k z.val).2) = L₀.charts k z.val := Prod.ext hfst.symm rfl
          change L₀.inverse k (r₀, (L₀.charts k z.val).2) = z.val
          rw [hpair, (L₀.product_charts k).2.1 htgt, (L₀.charts k).left_inv hsrc]) }
    exact ENat.card_congr e
  have hEach (k : ℕ) :=
    lintegral_abs_det_eq_lintegral_extended_fiber_card volume (q ∘ S.position ∘ p k)
      (hW_open k) (hh_smooth k) (hB_meas k) inter_subset_right
  refine ⟨fun k ↦ (hEach k).1.congr (.of_forall fun t ↦ congrArg ENat.toENNReal (hCard k t)),
    fun k ↦ ?_, hAll, hDisj⟩
  have hμ : L₀.arclength.restrict (U k) =
      ((volume.restrict (W k)).withDensity
        (fun τ ↦ ENNReal.ofReal ‖deriv (S.position ∘ p k) τ‖)).map (p k) := by
    rw [show L₀.arclength.restrict (U k) = _ from L₀.arclength_chart k]
    congr 1
    change volume.withDensity ((W k).indicator (fun τ ↦
      ENNReal.ofReal ‖fderiv ℝ (S.position ∘ L₀.inverse k) (r₀, τ) (0, 1)‖)) = _
    rw [withDensity_indicator (hW_open k).measurableSet]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (hW_open k).measurableSet] with τ hτ
    have hDiff := ((L₀.position_smooth k).differentiableOn one_ne_zero).differentiableAt
      ((L₀.charts k).open_target.mem_nhds hτ)
    rw [show deriv (S.position ∘ p k) τ =
      fderiv ℝ (S.position ∘ L₀.inverse k) (r₀, τ) (0, 1) from deriv_prod_fixed_fst _ hDiff]
  have hMass := congrArg (fun ν : Measure M ↦ ν (A k)) hμ
  rw [Measure.restrict_apply (hA_meas k), inter_eq_left.mpr (hA_sub k),
    Measure.map_apply (hp_meas k) (hA_meas k), withDensity_apply _ (hp_meas k (hA_meas k)),
    Measure.restrict_restrict (hp_meas k (hA_meas k))] at hMass
  calc ∫⁻ t : ℝ, (ENat.card ↥{z ∈ A k | (f_C z).re = t} : ℝ≥0∞)
      = ∫⁻ t : ℝ, (ENat.card ↥{τ ∈ B k | (q ∘ S.position ∘ p k) τ = t} : ℝ≥0∞) :=
        lintegral_congr fun t ↦ congrArg ENat.toENNReal (hCard k t).symm
    _ = ∫⁻ τ in B k, ENNReal.ofReal |(fderiv ℝ (q ∘ S.position ∘ p k) τ).det| := by
        simpa only [Pi.one_apply, mul_one] using ((hEach k).2 1 measurable_const).symm
    _ = ∫⁻ τ in B k, ENNReal.ofReal |deriv (q ∘ S.position ∘ p k) τ| := by
        refine setLIntegral_congr_fun (hB_meas k) fun τ _ ↦ ?_
        change ENNReal.ofReal |(fderiv ℝ (q ∘ S.position ∘ p k) τ).toLinearMap.det| = _
        rw [LinearMap.det_ring]; rfl
    _ ≤ ∫⁻ τ in B k, ENNReal.ofReal ‖deriv (S.position ∘ p k) τ‖ := by
        refine setLIntegral_mono' (hB_meas k) fun τ hτ ↦ ?_
        have hd := ((hS_smooth k).differentiableOn one_ne_zero).differentiableAt
          ((hW_open k).mem_nhds hτ.2)
        have hEq : deriv (q ∘ S.position ∘ p k) τ = q (deriv (S.position ∘ p k) τ) :=
          (q.hasFDerivAt.comp_hasDerivAt τ hd.hasDerivAt).deriv
        rw [hEq]
        exact ENNReal.ofReal_le_ofReal ((q.le_opNorm _).trans
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hq_norm (norm_nonneg _)))
    _ = L₀.arclength (A k) := hMass.symm

end Helpers

/-- The frontier of a trapped patch stays in the chosen closed material part.
Only the regular level there enters the area estimate. -/
private theorem area_trapped_under_gauss_level_le_in
    {M E ι : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : ProperImmersedSurfaceSlice M E)
    {e₀ : Fin 2 → E} (he₀ : Orthonormal ℝ e₀)
    (L₀ : RegularMaterialScalarLevel S (S.gaussTilt e₀ (1 / 256)))
    (hL₀_val : L₀.value < 1 / 64)
    (comp : Set M) (U_amb : Set E)
    (hcomp_closed : IsClosed comp)
    (hcomp_open : IsOpen (comp ∩ S.position ⁻¹' U_amb))
    (y : E) {R_clip : ℝ} (_hR_clip : 0 < R_clip)
    (hcb_sub : Metric.closedBall y R_clip ⊆ U_amb)
    (c₀ : Submodule.span ℝ (range e₀)) {R' S_tot : ℝ} (_hR' : 0 < R') (hStot : 0 ≤ S_tot)
    (t_both : Finset ι) (p_both : ι → Submodule.span ℝ (range e₀)) (d_both : ι → ℝ)
    (hd_both : ∀ v ∈ t_both, 0 ≤ d_both v)
    (hpw : ∀ v ∈ t_both, ∀ w ∈ t_both, v ≠ w →
      Disjoint (Metric.closedBall (p_both v) (d_both v)) (Metric.closedBall (p_both w) (d_both w)))
    (hsum : (∑ v ∈ t_both, d_both v) ≤ S_tot)
    (hball_in : ∀ v ∈ t_both, Metric.closedBall (p_both v) (d_both v) ⊆ Metric.ball c₀ R')
    (hSph_avoid : ∀ z ∈ comp, S.position z ∈ Metric.sphere y R_clip →
      ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘ S.position) z ∉ Metric.ball c₀ R')
    (hEmpty :
      (comp ∩ S.position ⁻¹' Metric.ball y R_clip ∩
          {z | S.gaussTilt e₀ (1 / 256) z < L₀.value}) ∩
        ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘ S.position) ⁻¹'
          (Metric.ball c₀ R' \ ⋃ v ∈ t_both, Metric.closedBall (p_both v) (d_both v)) = ∅) :
    let P₀ := Submodule.span ℝ (range e₀)
    let g₀ := P₀.orthogonalProjectionOnto ∘ S.position
    let U_low := comp ∩ S.position ⁻¹' Metric.ball y R_clip ∩
      {z | S.gaussTilt e₀ (1 / 256) z < L₀.value}
    S.area (U_low ∩ g₀ ⁻¹' Metric.ball c₀ R') ≤
      ENNReal.ofReal (8 * S_tot) * L₀.arclength (comp ∩ S.position ⁻¹' Metric.ball y R_clip) := by
  classical
  intro P₀ g₀ U_low
  let H : Set P₀ := ⋃ v ∈ t_both, Metric.closedBall (p_both v) (d_both v)
  let B_both : Set P₀ := Metric.ball c₀ R' \ H
  let W : Set M := U_low ∩ g₀ ⁻¹' Metric.ball c₀ R'
  let U_reg : Set M := comp ∩ S.position ⁻¹' Metric.ball y R_clip ∩
    {z | S.gaussTilt e₀ (1 / 256) z < 1 / 64}
  let b_iso : P₀ ≃ₗᵢ[ℝ] ℂ := spanLinearIsometryEquivComplex he₀
  let f_C : M → ℂ := fun z ↦ b_iso (g₀ z)
  have hf_tilt : Continuous (S.gaussTilt e₀ (1 / 256)) :=
    (contDiff_gaussTiltScore e₀ (by norm_num)).continuous.comp
      (continuous_subtype_val.comp S.continuous_tangentPlane)
  have hg₀_cont : Continuous g₀ :=
    P₀.orthogonalProjectionOnto.continuous.comp S.proper.continuous
  have hfC_cont : Continuous f_C := b_iso.continuous.comp hg₀_cont
  have hU_low_open : IsOpen U_low := by
    have heq : U_low = (comp ∩ S.position ⁻¹' U_amb) ∩ S.position ⁻¹' Metric.ball y R_clip ∩
        {z | S.gaussTilt e₀ (1 / 256) z < L₀.value} := by
      ext z; simp only [U_low, mem_inter_iff, mem_preimage, mem_ofPred_eq]
      exact ⟨fun ⟨⟨hc, hb⟩, ht⟩ ↦ ⟨⟨⟨hc, hcb_sub (Metric.ball_subset_closedBall hb)⟩, hb⟩, ht⟩,
        fun ⟨⟨⟨hc, _⟩, hb⟩, ht⟩ ↦ ⟨⟨hc, hb⟩, ht⟩⟩
    rw [heq]
    exact (hcomp_open.inter (Metric.isOpen_ball.preimage S.proper.continuous)).inter
      (isOpen_lt hf_tilt continuous_const)
  have hU_reg_open : IsOpen U_reg := by
    have heq : U_reg = (comp ∩ S.position ⁻¹' U_amb) ∩ S.position ⁻¹' Metric.ball y R_clip ∩
        {z | S.gaussTilt e₀ (1 / 256) z < 1 / 64} := by
      ext z; simp only [U_reg, mem_inter_iff, mem_preimage, mem_ofPred_eq]
      exact ⟨fun ⟨⟨hc, hb⟩, ht⟩ ↦ ⟨⟨⟨hc, hcb_sub (Metric.ball_subset_closedBall hb)⟩, hb⟩, ht⟩,
        fun ⟨⟨⟨hc, _⟩, hb⟩, ht⟩ ↦ ⟨⟨hc, hb⟩, ht⟩⟩
    rw [heq]
    exact (hcomp_open.inter (Metric.isOpen_ball.preimage S.proper.continuous)).inter
      (isOpen_lt hf_tilt continuous_const)
  have hW_open : IsOpen W := hU_low_open.inter (Metric.isOpen_ball.preimage hg₀_cont)
  have hW_sub_H : ∀ z ∈ W, g₀ z ∈ H := by
    intro z ⟨hz_low, hz_ball⟩
    by_contra hzH
    have : z ∈ U_low ∩ g₀ ⁻¹' B_both := ⟨hz_low, hz_ball, hzH⟩
    rw [hEmpty] at this
    exact this
  have hH_closed : IsClosed H := isClosed_biUnion_finset fun _ _ ↦ Metric.isClosed_closedBall
  have hcl_H : closure W ⊆ g₀ ⁻¹' H :=
    closure_minimal hW_sub_H (hH_closed.preimage hg₀_cont)
  have hcl_ball_c₀ : ∀ z ∈ closure W, g₀ z ∈ Metric.ball c₀ R' := by
    intro z hz
    obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.mp (hcl_H hz)
    exact hball_in v hv hzv
  have hcl_sub : closure W ⊆ comp ∩ S.position ⁻¹' Metric.ball y R_clip ∩
      {z | S.gaussTilt e₀ (1 / 256) z ≤ L₀.value} := by
    have hcl_raw : closure W ⊆ comp ∩ S.position ⁻¹' Metric.closedBall y R_clip ∩
        {z | S.gaussTilt e₀ (1 / 256) z ≤ L₀.value} :=
      closure_minimal (fun z hz ↦ ⟨⟨hz.1.1.1, Metric.ball_subset_closedBall hz.1.1.2⟩,
          by change S.gaussTilt e₀ (1 / 256) z ≤ L₀.value; exact le_of_lt hz.1.2⟩)
        ((hcomp_closed.inter (Metric.isClosed_closedBall.preimage S.proper.continuous)).inter
          (isClosed_Iic.preimage hf_tilt))
    intro z hz
    obtain ⟨⟨hz_c, hz_cb⟩, hz_t⟩ := hcl_raw hz
    refine ⟨⟨hz_c, ?_⟩, hz_t⟩
    refine Metric.mem_ball.mpr (lt_of_le_of_ne (Metric.mem_closedBall.mp hz_cb) fun heq ↦ ?_)
    exact hSph_avoid z hz_c (Metric.mem_sphere.mpr heq) (hcl_ball_c₀ z hz)
  have hcl_sub_reg : closure W ⊆ U_reg := fun z hz ↦
    let ⟨⟨hc, hb⟩, ht⟩ := hcl_sub hz
    ⟨⟨hc, hb⟩, ht.trans_lt hL₀_val⟩
  have hcl_comp : IsCompact (closure W) :=
    (S.proper.isCompact_preimage (isCompact_closedBall y R_clip)).of_isClosed_subset isClosed_closure
      (fun z hz ↦ Metric.ball_subset_closedBall (hcl_sub hz).1.2)
  have hfr_sub : frontier W ⊆ S.position ⁻¹' Metric.ball y R_clip ∩
      S.gaussTilt e₀ (1 / 256) ⁻¹' {L₀.value} := by
    intro z ⟨hz_cl, hz_ni⟩
    have hz_nw : z ∉ W := fun hw ↦ hz_ni (hW_open.interior_eq.symm ▸ hw)
    obtain ⟨⟨hz_c, hz_b⟩, hz_t⟩ := hcl_sub hz_cl
    refine ⟨hz_b, le_antisymm hz_t ?_⟩
    by_contra hlt
    push Not at hlt
    exact hz_nw ⟨⟨⟨hz_c, hz_b⟩, hlt⟩, hcl_ball_c₀ z hz_cl⟩
  have hfr_comp : IsCompact (frontier W) := hcl_comp.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hLoc : ∀ z ∈ U_reg, ∃ e : OpenPartialHomeomorph M ℂ,
      z ∈ e.source ∧ e.source ⊆ U_reg ∧ EqOn e f_C e.source := fun z hz ↦
    exists_local_homeo_complex_proj S he₀ hU_reg_open (fun x hx ↦ hx.2.le) hz
  -- Construct maximal vertical exit lifts for every point of `W`.
  have hLift_ex (z₀ : M) (hz₀ : z₀ ∈ W) :
      ∃ (z_star : M) (s_star : ℝ) (γ : ℝ → M),
        z_star ∈ frontier W ∧
        (f_C z₀).im < s_star ∧ s_star ≤ (f_C z₀).im + 2 * S_tot ∧
        ContinuousOn γ (Icc (f_C z₀).im s_star) ∧
        γ (f_C z₀).im = z₀ ∧ γ s_star = z_star ∧
        (∀ u ∈ Icc (f_C z₀).im s_star, γ u ∈ U_reg ∧ f_C (γ u) = ⟨(f_C z₀).re, u⟩) := by
    let t := (f_C z₀).re
    let s := (f_C z₀).im
    let Valid (b : ℝ) (γ : ℝ → M) : Prop :=
      ContinuousOn γ (Icc s b) ∧ γ s = z₀ ∧
        (∀ u ∈ Icc s b, γ u ∈ W) ∧ (∀ u ∈ Icc s b, f_C (γ u) = ⟨t, u⟩)
    let T : Set ℝ := {b : ℝ | s < b ∧ ∃ γ, Valid b γ}
    have hT_ne : T.Nonempty := by
      obtain ⟨e, hze, _, heq⟩ := hLoc z₀ (hcl_sub_reg (subset_closure hz₀))
      let e' := e.restrOpen (e.source ∩ W) (e.open_source.inter hW_open)
      have hze' : z₀ ∈ e'.source := by
        rw [OpenPartialHomeomorph.restrOpen_source]
        exact ⟨hze, hze, hz₀⟩
      have hf_eq : e' z₀ = ⟨t, s⟩ := by
        rw [OpenPartialHomeomorph.coe_restrOpen, heq hze]
      have htgt : ⟨t, s⟩ ∈ e'.target := hf_eq ▸ e'.map_source hze'
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp e'.open_target ⟨t, s⟩ htgt
      let b := s + ε / 2
      have hmem (u : ℝ) (hu : u ∈ Icc s b) : (⟨t, u⟩ : ℂ) ∈ e'.target := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : (⟨t, u⟩ : ℂ) - ⟨t, s⟩ = ⟨0, u - s⟩ := by apply Complex.ext <;> simp
        rw [hsub, Complex.norm_def, Complex.normSq_apply]
        simp only [zero_mul, zero_add]
        rw [Real.sqrt_mul_self (by linarith [hu.1])]
        dsimp only [b] at hu
        linarith [hu.2, hε]
      refine ⟨b, by dsimp only [b]; linarith, fun u ↦ e'.symm ⟨t, u⟩, ?_, ?_, ?_, ?_⟩
      · exact e'.continuousOn_symm.comp
          (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id) |>.continuousOn)
          (fun u hu ↦ hmem u hu)
      · change e'.symm ⟨t, s⟩ = z₀
        rw [← hf_eq, e'.left_inv hze']
      · intro u hu
        have hs' := e'.map_target (hmem u hu)
        rw [OpenPartialHomeomorph.restrOpen_source] at hs'
        exact hs'.2.2
      · intro u hu
        have hs' := e'.map_target (hmem u hu)
        rw [OpenPartialHomeomorph.restrOpen_source] at hs'
        rw [← heq hs'.1, show e (e'.symm ⟨t, u⟩) = e' (e'.symm ⟨t, u⟩) from rfl,
          e'.right_inv (hmem u hu)]
    have hT_bdd : ∀ b ∈ T, b ≤ s + 2 * S_tot := by
      rintro b ⟨hsb, γ, hγc, hγs, hγW, hγf⟩
      have hconn : IsPreconnected (g₀ '' (γ '' Icc s b)) :=
        (isPreconnected_Icc.image γ hγc).image g₀ hg₀_cont.continuousOn
      have hne : (g₀ '' (γ '' Icc s b)).Nonempty :=
        ⟨g₀ (γ s), γ s, ⟨s, left_mem_Icc.mpr hsb.le, rfl⟩, rfl⟩
      have hsub : g₀ '' (γ '' Icc s b) ⊆ H := by
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact hW_sub_H _ (hγW u hu)
      obtain ⟨v, hv, hsingle⟩ := subset_single_closedBall_of_isPreconnected
        hconn hne t_both p_both d_both hpw hsub
      have h0_mem : g₀ z₀ ∈ Metric.closedBall (p_both v) (d_both v) :=
        hsingle ⟨z₀, ⟨s, left_mem_Icc.mpr hsb.le, hγs⟩, rfl⟩
      have hb_mem : g₀ (γ b) ∈ Metric.closedBall (p_both v) (d_both v) :=
        hsingle ⟨γ b, ⟨b, right_mem_Icc.mpr hsb.le, rfl⟩, rfl⟩
      have hdist_le : dist (f_C (γ b)) (f_C z₀) ≤ 2 * S_tot := by
        have hd_v : d_both v ≤ S_tot :=
          (Finset.single_le_sum (fun w hw ↦ hd_both w hw) hv).trans hsum
        calc dist (f_C (γ b)) (f_C z₀)
            = dist (g₀ (γ b)) (g₀ z₀) := b_iso.isometry.dist_eq _ _
          _ ≤ dist (g₀ (γ b)) (p_both v) + dist (p_both v) (g₀ z₀) := dist_triangle _ _ _
          _ = dist (g₀ (γ b)) (p_both v) + dist (g₀ z₀) (p_both v) := by
                rw [dist_comm (p_both v) (g₀ z₀)]
          _ ≤ d_both v + d_both v :=
                add_le_add (Metric.mem_closedBall.mp hb_mem) (Metric.mem_closedBall.mp h0_mem)
          _ ≤ 2 * S_tot := by linarith
      have hdist_eq : dist (f_C (γ b)) (f_C z₀) = b - s := by
        rw [hγf b (right_mem_Icc.mpr hsb.le), dist_eq_norm]
        have hsub : (⟨t, b⟩ : ℂ) - f_C z₀ = ⟨0, b - s⟩ := by apply Complex.ext <;> simp [t, s]
        rw [hsub, Complex.norm_def, Complex.normSq_apply]
        simp only [zero_mul, zero_add]
        exact Real.sqrt_mul_self (by linarith)
      linarith
    have hBdd : BddAbove T := ⟨s + 2 * S_tot, hT_bdd⟩
    let s_star := sSup T
    have hs_lt : s < s_star := by
      obtain ⟨b₀, hb₀⟩ := hT_ne
      exact hb₀.1.trans_le (le_csSup hBdd hb₀)
    have hs_le : s_star ≤ s + 2 * S_tot := csSup_le hT_ne hT_bdd
    have hex_b (u : ℝ) (hu : u ∈ Ico s s_star) : ∃ b ∈ T, u < b := by
      have ⟨b, hbT, hub⟩ := exists_lt_of_lt_csSup hT_ne hu.2
      exact ⟨b, hbT, hub⟩
    choose b_of hb_of_mem hu_lt_b using fun u : Ico s s_star ↦ hex_b u.val u.property
    choose γ_of hγ_of using fun u : Ico s s_star ↦ (hb_of_mem u).2
    let γ_star (u : ℝ) : M := if hu : u ∈ Ico s s_star then γ_of ⟨u, hu⟩ u else z₀
    have hγ_agree (b : ℝ) (hb : b ∈ T) (γ : ℝ → M) (hγ : Valid b γ) :
        EqOn γ_star γ (Ico s b) := by
      intro u hu
      have hus : u ∈ Ico s s_star := ⟨hu.1, hu.2.trans_le (le_csSup hBdd hb)⟩
      dsimp only [γ_star]
      rw [dite_eq_left hus]
      let u_min := min b (b_of ⟨u, hus⟩)
      have hu_in : u ∈ Icc s u_min := ⟨hu.1, le_min hu.2.le (hu_lt_b ⟨u, hus⟩).le⟩
      have hs_in : s ∈ Icc s u_min := ⟨le_rfl, le_min hb.1.le (hb_of_mem ⟨u, hus⟩).1.le⟩
      have hsub1 : Icc s u_min ⊆ Icc s (b_of ⟨u, hus⟩) := Icc_subset_Icc_right (min_le_right _ _)
      have hsub2 : Icc s u_min ⊆ Icc s b := Icc_subset_Icc_right (min_le_left _ _)
      exact eqOn_lift_of_local_homeo hLoc isPreconnected_Icc
        ((hγ_of ⟨u, hus⟩).1.mono hsub1) (hγ.1.mono hsub2)
        (fun w hw ↦ hcl_sub_reg (subset_closure ((hγ_of ⟨u, hus⟩).2.2.1 w (hsub1 hw))))
        (fun w hw ↦ hcl_sub_reg (subset_closure (hγ.2.2.1 w (hsub2 hw))))
        (fun w hw ↦ ((hγ_of ⟨u, hus⟩).2.2.2 w (hsub1 hw)).trans (hγ.2.2.2 w (hsub2 hw)).symm)
        hs_in (((hγ_of ⟨u, hus⟩).2.1).trans hγ.2.1.symm) hu_in
    have hγ_star_cont : ContinuousOn γ_star (Ico s s_star) := by
      intro u hu
      obtain ⟨b, hbT, hub⟩ := hex_b u hu
      obtain ⟨γ, hγ⟩ := hbT.2
      have hagree := hγ_agree b hbT γ hγ
      have hmem_nhd : Ico s b ∈ 𝓝[Ico s s_star] u := by
        refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Iio b, Iio_mem_nhds hub, ?_⟩
        intro w ⟨hw1, hw2⟩
        exact ⟨hw2.1, hw1⟩
      have hcont_at : ContinuousWithinAt γ (Ico s s_star) u := by
        refine (hγ.1 u ⟨hu.1, hub.le⟩).mono_of_mem_nhdsWithin ?_
        filter_upwards [hmem_nhd] with w hw
        exact ⟨hw.1, hw.2.le⟩
      exact hcont_at.congr_of_eventuallyEq
        (Filter.eventually_of_mem hmem_nhd fun w hw ↦ hagree hw)
        (hagree ⟨hu.1, hub⟩)
    have hγ_star_s : γ_star s = z₀ := by
      obtain ⟨b₀, hb₀⟩ := hT_ne
      obtain ⟨γ₀, hγ₀⟩ := hb₀.2
      exact (hγ_agree b₀ hb₀ γ₀ hγ₀ ⟨le_rfl, hb₀.1⟩).trans hγ₀.2.1
    have hγ_star_W (u : ℝ) (hu : u ∈ Ico s s_star) : γ_star u ∈ W := by
      dsimp only [γ_star]
      rw [dite_eq_left hu]
      exact (hγ_of ⟨u, hu⟩).2.2.1 u ⟨hu.1, (hu_lt_b ⟨u, hu⟩).le⟩
    have hγ_star_f (u : ℝ) (hu : u ∈ Ico s s_star) : f_C (γ_star u) = ⟨t, u⟩ := by
      dsimp only [γ_star]
      rw [dite_eq_left hu]
      exact (hγ_of ⟨u, hu⟩).2.2.2 u ⟨hu.1, (hu_lt_b ⟨u, hu⟩).le⟩
    -- Take a cluster point in compact `closure W` as `u → s_star⁻`.
    let F_lim : Filter ℝ := 𝓝[Ico s s_star] s_star
    have hF_neBot : F_lim.NeBot := by
      dsimp only [F_lim]
      rw [nhdsWithin_Ico_eq_nhdsLT hs_lt]
      exact nhdsLT_neBot s_star
    have hmem_cl : ∀ᶠ u in F_lim, γ_star u ∈ closure W := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact subset_closure (hγ_star_W u hu)
    have : (Filter.map γ_star F_lim).NeBot := hF_neBot.map γ_star
    obtain ⟨z_star, hz_cl, hclust⟩ :=
      hcl_comp.exists_clusterPt (Filter.le_principal_iff.mpr (Filter.mem_map.mpr hmem_cl))
    have hf_lim : Tendsto (f_C ∘ γ_star) F_lim (𝓝 ⟨t, s_star⟩) := by
      have ht : Tendsto (fun u : ℝ ↦ (⟨t, u⟩ : ℂ)) F_lim (𝓝 ⟨t, s_star⟩) :=
        ((Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)).tendsto s_star).mono_left
          nhdsWithin_le_nhds
      exact ht.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun u hu ↦ (hγ_star_f u hu).symm)
    have hf_zstar : f_C z_star = ⟨t, s_star⟩ := by
      have hcl_f : ClusterPt (f_C z_star) (𝓝 ⟨t, s_star⟩) :=
        hclust.map hfC_cont.continuousAt hf_lim
      exact eq_of_nhds_neBot hcl_f
    obtain ⟨e_star, hz_src, he_sub, he_eq⟩ := hLoc z_star (hcl_sub_reg hz_cl)
    have htarget : (⟨t, s_star⟩ : ℂ) ∈ e_star.target := by
      rw [← hf_zstar, ← he_eq hz_src]
      exact e_star.map_source hz_src
    obtain ⟨ε, hε, hball_e⟩ := Metric.isOpen_iff.mp e_star.open_target ⟨t, s_star⟩ htarget
    let u_lo := max s (s_star - ε / 2)
    have hu_lo_lt : u_lo < s_star := max_lt hs_lt (by linarith)
    have hmem_e (u : ℝ) (hu : u ∈ Icc u_lo s_star) : (⟨t, u⟩ : ℂ) ∈ e_star.target := by
      apply hball_e
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : (⟨t, u⟩ : ℂ) - ⟨t, s_star⟩ = ⟨0, u - s_star⟩ := by apply Complex.ext <;> simp
      rw [hsub, Complex.norm_def, Complex.normSq_apply]
      simp only [zero_mul, zero_add]
      have : u - s_star = -(s_star - u) := by ring
      rw [this, neg_mul_neg, Real.sqrt_mul_self (by linarith [hu.2])]
      have : s_star - ε / 2 ≤ u_lo := le_max_right _ _
      linarith [hu.1]
    let η (u : ℝ) : M := e_star.symm ⟨t, u⟩
    have hη_cont : ContinuousOn η (Icc u_lo s_star) :=
      e_star.continuousOn_symm.comp
        (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id) |>.continuousOn)
        (fun u hu ↦ hmem_e u hu)
    have hη_reg (u : ℝ) (hu : u ∈ Icc u_lo s_star) : η u ∈ U_reg :=
      he_sub (e_star.map_target (hmem_e u hu))
    have hη_f (u : ℝ) (hu : u ∈ Icc u_lo s_star) : f_C (η u) = ⟨t, u⟩ := by
      rw [← he_eq (e_star.map_target (hmem_e u hu)), e_star.right_inv (hmem_e u hu)]
    have hη_end : η s_star = z_star := by
      change e_star.symm ⟨t, s_star⟩ = z_star
      rw [← hf_zstar, ← he_eq hz_src, e_star.left_inv hz_src]
    -- Since `z_star` is a cluster point, `γ_star` hits `e_star.source` on `Ioo u_lo s_star`.
    have hhit : ∃ u₀ ∈ Ioo u_lo s_star, γ_star u₀ ∈ e_star.source := by
      have hfreq : ∃ᶠ u in F_lim, γ_star u ∈ e_star.source :=
        frequently_map.mp (clusterPt_iff_frequently.mp hclust e_star.source
          (e_star.open_source.mem_nhds hz_src))
      have hmem_ioo : Ioo u_lo s_star ∈ F_lim := by
        refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Ioi u_lo, Ioi_mem_nhds hu_lo_lt, ?_⟩
        intro w ⟨hw1, hw2⟩
        exact ⟨hw1, hw2.2⟩
      exact (hfreq.and_eventually hmem_ioo).exists.imp fun u ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
    obtain ⟨u₀, hu₀, hγu₀⟩ := hhit
    have hγu₀_eq : γ_star u₀ = η u₀ := by
      have h1 : e_star (γ_star u₀) = ⟨t, u₀⟩ :=
        (he_eq hγu₀).trans (hγ_star_f u₀ ⟨(le_max_left _ _).trans hu₀.1.le, hu₀.2⟩)
      exact (e_star.left_inv hγu₀).symm.trans (congrArg e_star.symm h1)
    have htail_eq : EqOn γ_star η (Ico u_lo s_star) :=
      eqOn_lift_of_local_homeo hLoc isPreconnected_Ico
        (hγ_star_cont.mono (Ico_subset_Ico_left (le_max_left _ _)))
        (hη_cont.mono Ico_subset_Icc_self)
        (fun w hw ↦ hcl_sub_reg (subset_closure (hγ_star_W w ⟨(le_max_left _ _).trans hw.1, hw.2⟩)))
        (fun w hw ↦ hη_reg w (Ico_subset_Icc_self hw))
        (fun w hw ↦ (hγ_star_f w ⟨(le_max_left _ _).trans hw.1, hw.2⟩).trans
          (hη_f w (Ico_subset_Icc_self hw)).symm)
        (Ioo_subset_Ico_self hu₀) hγu₀_eq
    -- Prove `z_star ∈ frontier W` by maximality of `s_star = sSup T`.
    have hz_fr : z_star ∈ frontier W := by
      refine ⟨hz_cl, fun hz_int ↦ ?_⟩
      have hz_W : z_star ∈ W := interior_subset hz_int
      have hopen_η : e_star.source ∩ W ∈ 𝓝 z_star :=
        (e_star.open_source.inter hW_open).mem_nhds ⟨hz_src, hz_W⟩
      have hη_at : ContinuousAt (fun u : ℝ ↦ e_star.symm ⟨t, u⟩) s_star :=
        (e_star.continuousOn_symm.continuousAt (e_star.open_target.mem_nhds htarget)).comp
          ((Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt)
      have hev_W : ∀ᶠ u in 𝓝 s_star, e_star.symm ⟨t, u⟩ ∈ W := by
        have := hη_at.preimage_mem_nhds (by rw [show e_star.symm ⟨t, s_star⟩ = z_star from hη_end]; exact hopen_η)
        filter_upwards [this] with u hu
        exact hu.2
      have hev_t : ∀ᶠ u in 𝓝 s_star, (⟨t, u⟩ : ℂ) ∈ e_star.target :=
        ((Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt).preimage_mem_nhds
          (e_star.open_target.mem_nhds htarget)
      obtain ⟨δ', hδ', hball_δ⟩ := Metric.eventually_nhds_iff_ball.mp (hev_W.and hev_t)
      let b' := s_star + δ' / 2
      have hmem_ext (u : ℝ) (hu : u ∈ Icc s_star b') : η u ∈ W ∧ (⟨t, u⟩ : ℂ) ∈ e_star.target :=
        hball_δ u (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
          dsimp only [b'] at hu; linarith [hu.2, hδ'])
      let γ_ext (u : ℝ) : M := if u < s_star then γ_star u else η u
      have hγ_ext_cont : ContinuousOn γ_ext (Icc s b') := by
        intro u hu
        by_cases hlt : u < s_star
        · have hnhd : Ico s s_star ∈ 𝓝[Icc s b'] u := by
            refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Iio s_star, Iio_mem_nhds hlt, ?_⟩
            intro w ⟨hw1, hw2⟩
            exact ⟨hw2.1, hw1⟩
          exact ((hγ_star_cont u ⟨hu.1, hlt⟩).mono_of_mem_nhdsWithin
            (Filter.eventually_of_mem hnhd fun w hw ↦ hw)).congr_of_eventuallyEq
            (Filter.eventually_of_mem hnhd fun w hw ↦ by simp [γ_ext, hw.2])
            (by simp [γ_ext, hlt])
        · push Not at hlt
          have hgt : u_lo < u := hu_lo_lt.trans_le hlt
          have hη_ext_cont : ContinuousOn η (Icc u_lo b') :=
            e_star.continuousOn_symm.comp
              (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id) |>.continuousOn)
              (fun w hw ↦ by
                by_cases hws : w ≤ s_star
                · exact hmem_e w ⟨hw.1, hws⟩
                · exact (hmem_ext w ⟨le_of_not_ge hws, hw.2⟩).2)
          have hnhd : Icc u_lo b' ∈ 𝓝[Icc s b'] u := by
            refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Ioi u_lo, Ioi_mem_nhds hgt, ?_⟩
            intro w ⟨hw1, hw2⟩
            exact ⟨hw1.le, hw2.2⟩
          have hEq : ∀ w ∈ Icc u_lo b', γ_ext w = η w := by
            intro w hw
            by_cases hws : w < s_star
            · simp only [γ_ext, ite_eq_left hws]
              exact htail_eq ⟨hw.1, hws⟩
            · simp [γ_ext, hws]
          exact ((hη_ext_cont u ⟨hgt.le, hu.2⟩).mono_of_mem_nhdsWithin
            (Filter.eventually_of_mem hnhd fun w hw ↦ hw)).congr_of_eventuallyEq
            (Filter.eventually_of_mem hnhd fun w hw ↦ hEq w hw)
            (hEq u ⟨hgt.le, hu.2⟩)
      have hb'_T : b' ∈ T := by
        refine ⟨by dsimp only [b']; linarith, γ_ext, hγ_ext_cont, ?_, ?_, ?_⟩
        · simp [γ_ext, hs_lt, hγ_star_s]
        · intro u hu
          by_cases hlt : u < s_star
          · simp only [γ_ext, ite_eq_left hlt]; exact hγ_star_W u ⟨hu.1, hlt⟩
          · simp only [γ_ext, ite_eq_right hlt]; exact (hmem_ext u ⟨le_of_not_gt hlt, hu.2⟩).1
        · intro u hu
          by_cases hlt : u < s_star
          · simp only [γ_ext, ite_eq_left hlt]; exact hγ_star_f u ⟨hu.1, hlt⟩
          · simp only [γ_ext, ite_eq_right hlt]
            have ht' := (hmem_ext u ⟨le_of_not_gt hlt, hu.2⟩).2
            rw [← he_eq (e_star.map_target ht'), e_star.right_inv ht']
      have hcontr := le_csSup hBdd hb'_T
      dsimp only [b'] at hcontr
      linarith
    -- Assemble full continuous lift on `Icc s s_star`.
    let γ_full (u : ℝ) : M := if u < s_star then γ_star u else z_star
    have hγ_full_cont : ContinuousOn γ_full (Icc s s_star) := by
      intro u hu
      by_cases hlt : u < s_star
      · have hnhd : Ico s s_star ∈ 𝓝[Icc s s_star] u := by
          refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Iio s_star, Iio_mem_nhds hlt, ?_⟩
          intro w ⟨hw1, hw2⟩
          exact ⟨hw2.1, hw1⟩
        exact ((hγ_star_cont u ⟨hu.1, hlt⟩).mono_of_mem_nhdsWithin
          (Filter.eventually_of_mem hnhd fun w hw ↦ hw)).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnhd fun w hw ↦ by simp [γ_full, hw.2])
          (by simp [γ_full, hlt])
      · have hu_eq : u = s_star := le_antisymm hu.2 (le_of_not_gt hlt)
        subst hu_eq
        have hnhd : Icc u_lo s_star ∈ 𝓝[Icc s s_star] s_star := by
          refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Ioi u_lo, Ioi_mem_nhds hu_lo_lt, ?_⟩
          intro w ⟨hw1, hw2⟩
          exact ⟨hw1.le, hw2.2⟩
        have hEq : ∀ w ∈ Icc u_lo s_star, γ_full w = η w := by
          intro w hw
          by_cases hws : w < s_star
          · simp only [γ_full, ite_eq_left hws]
            exact htail_eq ⟨hw.1, hws⟩
          · have : w = s_star := le_antisymm hw.2 (le_of_not_gt hws)
            simp [γ_full, this, hη_end]
        exact ((hη_cont s_star ⟨hu_lo_lt.le, le_rfl⟩).mono_of_mem_nhdsWithin
          (Filter.eventually_of_mem hnhd fun w hw ↦ hw)).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnhd fun w hw ↦ hEq w hw)
          (hEq s_star ⟨hu_lo_lt.le, le_rfl⟩)
    refine ⟨z_star, s_star, γ_full, hz_fr, hs_lt, hs_le, hγ_full_cont,
      by change γ_full s = z₀; dsimp only [γ_full]; rw [ite_eq_left hs_lt, hγ_star_s],
      by simp [γ_full], ?_⟩
    intro u hu
    by_cases hlt : u < s_star
    · simp only [γ_full, ite_eq_left hlt]
      exact ⟨hcl_sub_reg (subset_closure (hγ_star_W u ⟨hu.1, hlt⟩)), hγ_star_f u ⟨hu.1, hlt⟩⟩
    · have : u = s_star := le_antisymm hu.2 (le_of_not_gt hlt)
      simp only [γ_full, this, lt_irrefl, ite_false]
      exact ⟨hcl_sub_reg hz_cl, hf_zstar⟩
  -- Handle `S_tot = 0` directly (implies `W = ∅`).
  by_cases hStot0 : S_tot = 0
  · have hW_empty : W = ∅ := by
      ext z₀
      simp only [mem_empty_iff_false, iff_false]
      intro hz₀
      obtain ⟨_, s_star, _, _, hlt, hle, _, _, _, _⟩ := hLift_ex z₀ hz₀
      linarith
    simp [W, hW_empty, hStot0]
  have hStot_pos : 0 < S_tot := lt_of_le_of_ne hStot (Ne.symm hStot0)
  by_cases hArc_top : L₀.arclength (comp ∩ S.position ⁻¹' Metric.ball y R_clip) = ⊤
  · rw [hArc_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith)).ne']
    exact le_top
  -- Define the `Exit` map on `W` and show fiberwise injectivity.
  choose exitPt sStar γLift hexit_fr hsStar_gt hsStar_le hγ_cont hγ_start hγ_end hγ_spec
    using fun z₀ : W ↦ hLift_ex z₀.val z₀.property
  have hexit_re (z₀ : W) : (f_C (exitPt z₀)).re = (f_C z₀.val).re := by
    have h := (hγ_spec z₀ (sStar z₀) ⟨(hsStar_gt z₀).le, le_rfl⟩).2
    rw [hγ_end z₀] at h
    simpa using congrArg Complex.re h
  have hexit_im (z₀ : W) : sStar z₀ = (f_C (exitPt z₀)).im := by
    have h := (hγ_spec z₀ (sStar z₀) ⟨(hsStar_gt z₀).le, le_rfl⟩).2
    rw [hγ_end z₀] at h
    simpa using (congrArg Complex.im h).symm
  have hexit_inj (t s : ℝ) (z₁ z₂ : W)
      (hf₁ : f_C z₁.val = ⟨t, s⟩) (hf₂ : f_C z₂.val = ⟨t, s⟩)
      (heq : exitPt z₁ = exitPt z₂) : z₁ = z₂ := by
    have hs₁ : (f_C z₁.val).im = s := congrArg Complex.im hf₁
    have hs₂ : (f_C z₂.val).im = s := congrArg Complex.im hf₂
    have ht₁ : (f_C z₁.val).re = t := congrArg Complex.re hf₁
    have ht₂ : (f_C z₂.val).re = t := congrArg Complex.re hf₂
    have hss : sStar z₁ = sStar z₂ := by rw [hexit_im z₁, hexit_im z₂, heq]
    let s_end := sStar z₁
    have hI₁ : Icc s s_end = Icc (f_C z₁.val).im (sStar z₁) := by rw [hs₁]
    have hI₂ : Icc s s_end = Icc (f_C z₂.val).im (sStar z₂) := by
      dsimp only [s_end]; rw [hs₂, hss]
    have hEnd : γLift z₁ s_end = γLift z₂ s_end := by
      dsimp only [s_end]; rw [hγ_end z₁, hss, hγ_end z₂, heq]
    have hStart : γLift z₁ s = γLift z₂ s :=
      eqOn_lift_of_local_homeo hLoc isPreconnected_Icc
        (hI₁ ▸ hγ_cont z₁) (hI₂ ▸ hγ_cont z₂)
        (fun u hu ↦ (hγ_spec z₁ u (hI₁ ▸ hu)).1)
        (fun u hu ↦ (hγ_spec z₂ u (hI₂ ▸ hu)).1)
        (fun u hu ↦ by
          rw [(hγ_spec z₁ u (hI₁ ▸ hu)).2, (hγ_spec z₂ u (hI₂ ▸ hu)).2, ht₁, ht₂])
        ⟨(hs₁ ▸ (hsStar_gt z₁)).le, le_rfl⟩ hEnd ⟨le_rfl, (hs₁ ▸ (hsStar_gt z₁)).le⟩
    apply Subtype.ext
    have h1 : γLift z₁ s = z₁.val := hs₁ ▸ hγ_start z₁
    have h2 : γLift z₂ s = z₂.val := hs₂ ▸ hγ_start z₂
    rw [← h1, ← h2, hStart]
  -- Step 4a: Lower bound `S.area W` by projected fiber count using `gaussTilt < 1/64`.
  let N_W (w : ℂ) : ℝ≥0∞ := (ENat.card ↥{z ∈ W | f_C z = w} : ℝ≥0∞)
  obtain ⟨hNW_meas, hArea_le_N, _⟩ :=
    S.lintegral_projected_fiber_card_bounds P₀ b_iso hW_open.measurableSet (1 / 4 : ℝ)
      (fun i z hz hinv ↦ by
        have hsrc : S.inverse i z ∈ (S.charts i).source := by
          rw [S.inverse_eq i hz]; exact (S.charts i).map_target hz
        have hTilt : gaussTiltScore e₀ (1 / 256)
            (fderiv ℝ (S.position ∘ S.inverse i) z).toLinearMap.range.starProjection ≤ 1 / 64 := by
          have hlt : S.gaussTilt e₀ (1 / 256) (S.inverse i z) < 1 / 64 :=
            (hcl_sub_reg (subset_closure hinv)).2
          have hle : gaussTiltScore e₀ (1 / 256) (S.tangentPlane (S.inverse i z)).val ≤ 1 / 64 :=
            le_of_lt hlt
          rw [S.tangentPlane_val_eq_chart_range_starProjection hsrc, S.inverse_eq i hz,
            (S.charts i).right_inv hz] at hle
          exact hle
        have hDimT : Module.finrank ℝ (fderiv ℝ (S.position ∘ S.inverse i) z).toLinearMap.range = 2 := by
          rw [LinearMap.finrank_range_of_inj (S.injective_position_fderiv i hz)]
          simp [Module.finrank_prod]
        exact quarter_le_tangentProjectionJacobian_of_gaussTiltScore_le he₀ hDimT hTilt)
  -- Step 4b: Disjointify `frontier W` across `L₀.charts` and bound vertical fiber integrals.
  let A (k : ℕ) : Set M := frontier W ∩ disjointed (fun j ↦ (L₀.charts j).source) k
  let N_k (k : ℕ) (t : ℝ) : ℝ≥0∞ := (ENat.card ↥{z ∈ A k | (f_C z).re = t} : ℝ≥0∞)
  obtain ⟨hNk_meas, hNk_le, hA_union, hA_disj⟩ :=
    lintegral_re_fiber_card_frontier_le_arclength S L₀ b_iso hfr_comp.measurableSet
      (hfr_sub.trans inter_subset_right)
  change ∀ k, AEMeasurable (N_k k) volume at hNk_meas
  change ∀ k, (∫⁻ t : ℝ, N_k k t) ≤ L₀.arclength (A k) at hNk_le
  change (⋃ k, A k) = frontier W at hA_union
  change Pairwise (Disjoint on A) at hA_disj
  have hA_meas (k : ℕ) : MeasurableSet (A k) :=
    hfr_comp.measurableSet.inter
      (MeasurableSet.disjointed (fun j ↦ (L₀.charts j).open_source.measurableSet) k)
  have hsum_A_le : (∑' k, L₀.arclength (A k)) ≤ L₀.arclength (comp ∩ S.position ⁻¹' Metric.ball y R_clip) := by
    rw [← measure_iUnion hA_disj hA_meas, hA_union]
    exact measure_mono fun _ hz ↦ (hcl_sub (frontier_subset_closure hz)).1
  have hNk_fin_ae : ∀ᵐ t : ℝ ∂volume, ∀ k : ℕ, Finite ↥{z ∈ A k | (f_C z).re = t} := by
    rw [ae_all_iff]
    intro k
    have hlt_top : (∫⁻ t : ℝ, N_k k t) < ⊤ :=
      ((hNk_le k).trans ((le_tsum (fun j ↦ L₀.arclength (A j)) k).trans hsum_A_le)).trans_lt
        (lt_top_iff_ne_top.mpr hArc_top)
    filter_upwards [ae_lt_top' (hNk_meas k) hlt_top.ne] with t ht
    exact ENat.card_lt_top.mp (ENat.toENNReal_lt_top.mp ht)
  -- Step 4c: Replace `N_W` by a measurable representative to apply Tonelli cleanly.
  let M_W : ℂ → ℝ≥0∞ := hNW_meas.mk N_W
  have hMW_meas : Measurable M_W := hNW_meas.measurable_mk
  have hMW_ae : N_W =ᵐ[volume] M_W := hNW_meas.ae_eq_mk
  have hprod_ae : ∀ᵐ p : ℝ × ℝ ∂volume.prod volume, M_W ⟨p.1, p.2⟩ = N_W ⟨p.1, p.2⟩ := by
    have hmp := Complex.volume_preserving_equiv_real_prod.symm
    have heq := hmp.quasiMeasurePreserving.ae_eq_comp hMW_ae.symm
    filter_upwards [heq] with p hp
    exact hp
  have hslice_ae : ∀ᵐ t : ℝ ∂volume, ∫⁻ s : ℝ, M_W ⟨t, s⟩ = ∫⁻ s : ℝ, N_W ⟨t, s⟩ := by
    filter_upwards [Measure.ae_ae_of_ae_prod hprod_ae] with t ht
    exact lintegral_congr_ae ht
  have hTonelli : (∫⁻ w : ℂ, N_W w) = ∫⁻ t : ℝ, ∫⁻ s : ℝ, M_W ⟨t, s⟩ := by
    have h1 : (∫⁻ w : ℂ, N_W w) = ∫⁻ w : ℂ, M_W w := lintegral_congr_ae hMW_ae
    have h2 : (∫⁻ w : ℂ, M_W w) = ∫⁻ p : ℝ × ℝ, M_W ⟨p.1, p.2⟩ := by
      have := Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding M_W
      exact this.symm
    have h3 : Measurable (fun p : ℝ × ℝ ↦ M_W ⟨p.1, p.2⟩) :=
      hMW_meas.comp Complex.equivRealProdCLM.symm.continuous.measurable
    rw [h1, h2, Measure.volume_eq_prod, lintegral_prod _ h3.aemeasurable]
  -- Pointwise vertical slice bound for a.e. `t`.
  have hslice_le : ∀ᵐ t : ℝ ∂volume,
      (∫⁻ s : ℝ, M_W ⟨t, s⟩) ≤ ENNReal.ofReal (2 * S_tot) * ∑' k, N_k k t := by
    filter_upwards [hslice_ae, hNk_fin_ae] with t ht_eq ht_fin
    rw [ht_eq]
    let F_k (k : ℕ) := ↥{z ∈ A k | (f_C z).re = t}
    let _ (k : ℕ) : Finite (F_k k) := ht_fin k
    let _ (k : ℕ) : Fintype (F_k k) := Fintype.ofFinite (F_k k)
    let G_k (k : ℕ) (s : ℝ) : ℝ≥0∞ :=
      ∑ z : F_k k,
        (Icc ((f_C z.val).im - 2 * S_tot) (f_C z.val).im).indicator (1 : ℝ → ℝ≥0∞) s
    have hG_meas (k : ℕ) : Measurable (G_k k) :=
      Finset.measurable_sum Finset.univ fun _ _ ↦
        (measurable_const : Measurable (1 : ℝ → ℝ≥0∞)).indicator measurableSet_Icc
    have hpt (s : ℝ) : N_W ⟨t, s⟩ ≤ ∑' k, G_k k s := by
      let S_ts := ↥{z ∈ W | f_C z = ⟨t, s⟩}
      let H_k (k : ℕ) := ↥{z ∈ A k | (f_C z).re = t ∧
        s ∈ Icc ((f_C z).im - 2 * S_tot) (f_C z).im}
      let Φ : S_ts → Σ k : ℕ, H_k k := fun z ↦
        let w : W := ⟨z.val, z.property.1⟩
        let k : ℕ := Classical.choose (mem_iUnion.mp (hA_union.symm ▸ hexit_fr w))
        have hk : exitPt w ∈ A k := Classical.choose_spec (mem_iUnion.mp (hA_union.symm ▸ hexit_fr w))
        have hre : (f_C (exitPt w)).re = t :=
          (hexit_re w).trans (congrArg Complex.re z.property.2)
        have him_s : (f_C z.val).im = s := congrArg Complex.im z.property.2
        have him_mem : s ∈ Icc ((f_C (exitPt w)).im - 2 * S_tot) (f_C (exitPt w)).im := by
          rw [← hexit_im w, ← him_s]
          exact ⟨by linarith [hsStar_le w], (hsStar_gt w).le⟩
        ⟨k, ⟨exitPt w, hk, hre, him_mem⟩⟩
      have hΦ_inj : Injective Φ := by
        intro z₁ z₂ h
        have hval : exitPt ⟨z₁.val, z₁.property.1⟩ = exitPt ⟨z₂.val, z₂.property.1⟩ := by
          have := congrArg (fun p : Σ k, H_k k ↦ p.2.val) h
          exact this
        have heqW : (⟨z₁.val, z₁.property.1⟩ : W) = ⟨z₂.val, z₂.property.1⟩ :=
          hexit_inj t s ⟨z₁.val, z₁.property.1⟩ ⟨z₂.val, z₂.property.1⟩
            z₁.property.2 z₂.property.2 hval
        exact Subtype.ext (congrArg (fun x : W ↦ x.val) heqW)
      have hcard_le : (ENat.card S_ts : ℝ≥0∞) ≤ ∑' k : ℕ, (ENat.card (H_k k) : ℝ≥0∞) := by
        calc (ENat.card S_ts : ℝ≥0∞)
            ≤ (ENat.card (Σ k : ℕ, H_k k) : ℝ≥0∞) :=
              ENat.toENNReal_mono (ENat.card_le_card_of_injective hΦ_inj)
          _ = ∑' _ : Σ k : ℕ, H_k k, (1 : ℝ≥0∞) := (ENNReal.tsum_one).symm
          _ = ∑' k : ℕ, ∑' _ : H_k k, (1 : ℝ≥0∞) := tsum_sigma' (fun _ ↦ (1 : ℝ≥0∞))
          _ = ∑' k : ℕ, (ENat.card (H_k k) : ℝ≥0∞) := tsum_congr fun _ ↦ ENNReal.tsum_one
      have hHk_eq (k : ℕ) : (ENat.card (H_k k) : ℝ≥0∞) = G_k k s := by
        let P_k (z : F_k k) : Prop := s ∈ Icc ((f_C z.val).im - 2 * S_tot) (f_C z.val).im
        let eqv : H_k k ≃ {z : F_k k // P_k z} :=
          { toFun := fun z ↦ ⟨⟨z.val, z.property.1, z.property.2.1⟩, z.property.2.2⟩
            invFun := fun z ↦ ⟨z.val.val, z.val.property.1, z.val.property.2, z.property⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [ENat.card_congr eqv, show ENat.card {z : F_k k // P_k z} =
          (Nat.card {z : F_k k // P_k z} : ℕ∞) from ENat.card_eq_coe_natCard _]
        simp only [ENat.toENNReal_coe, G_k, indicator_apply, Pi.one_apply]
        rw [Finset.sum_boole, ← Fintype.card_subtype P_k, Nat.card_eq_fintype_card]
      exact hcard_le.trans_eq (tsum_congr hHk_eq)
    calc ∫⁻ s : ℝ, N_W ⟨t, s⟩
        ≤ ∫⁻ s : ℝ, ∑' k, G_k k s := lintegral_mono hpt
      _ = ∑' k, ∫⁻ s : ℝ, G_k k s := lintegral_tsum fun k ↦ (hG_meas k).aemeasurable
      _ = ∑' k, ENNReal.ofReal (2 * S_tot) * N_k k t := tsum_congr fun k ↦ by
            have hterm (z : F_k k) :
                (∫⁻ s : ℝ, (Icc ((f_C z.val).im - 2 * S_tot) (f_C z.val).im).indicator
                  (1 : ℝ → ℝ≥0∞) s) = ENNReal.ofReal (2 * S_tot) := by
              rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc, sub_sub_cancel]
            calc ∫⁻ s : ℝ, G_k k s
                = ∫⁻ s : ℝ, ∑' z : F_k k,
                    (Icc ((f_C z.val).im - 2 * S_tot) (f_C z.val).im).indicator (1 : ℝ → ℝ≥0∞) s :=
                  lintegral_congr fun s ↦ (tsum_fintype _).symm
              _ = ∑' z : F_k k, ∫⁻ s : ℝ,
                    (Icc ((f_C z.val).im - 2 * S_tot) (f_C z.val).im).indicator (1 : ℝ → ℝ≥0∞) s :=
                  lintegral_tsum fun _ ↦
                    ((measurable_const : Measurable (1 : ℝ → ℝ≥0∞)).indicator
                      measurableSet_Icc).aemeasurable
              _ = ∑' _ : F_k k, ENNReal.ofReal (2 * S_tot) := tsum_congr hterm
              _ = ∑ _ : F_k k, ENNReal.ofReal (2 * S_tot) := tsum_fintype _
              _ = ENNReal.ofReal (2 * S_tot) * N_k k t := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
                  congr 1
                  simp only [N_k, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
                  exact congrArg Nat.cast (Fintype.card_congr (Equiv.refl _))
      _ = ENNReal.ofReal (2 * S_tot) * ∑' k, N_k k t := ENNReal.tsum_mul_left
  -- Integrate over `t` and divide out the Jacobian lower bound `1/4`.
  have hN_bound : (∫⁻ w : ℂ, N_W w) ≤
      ENNReal.ofReal (2 * S_tot) * L₀.arclength (comp ∩ S.position ⁻¹' Metric.ball y R_clip) := by
    calc ∫⁻ w : ℂ, N_W w
        = ∫⁻ t : ℝ, ∫⁻ s : ℝ, M_W ⟨t, s⟩ := hTonelli
      _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal (2 * S_tot) * ∑' k, N_k k t := lintegral_mono_ae hslice_le
      _ = ENNReal.ofReal (2 * S_tot) * ∫⁻ t : ℝ, ∑' k, N_k k t :=
            lintegral_const_mul'' _ (AEMeasurable.tsum hNk_meas)
      _ = ENNReal.ofReal (2 * S_tot) * ∑' k, ∫⁻ t : ℝ, N_k k t := by
            rw [lintegral_tsum hNk_meas]
      _ ≤ ENNReal.ofReal (2 * S_tot) * ∑' k, L₀.arclength (A k) :=
            mul_le_mul_right (tsum_le_tsum hNk_le) _
      _ ≤ ENNReal.ofReal (2 * S_tot) * L₀.arclength (comp ∩ S.position ⁻¹' Metric.ball y R_clip) :=
            mul_le_mul_right hsum_A_le _
  have hquarter : ENNReal.ofReal (1 / 4 : ℝ) * S.area W ≤
      ENNReal.ofReal (2 * S_tot) * L₀.arclength (comp ∩ S.position ⁻¹' Metric.ball y R_clip) :=
    hArea_le_N.trans hN_bound
  calc S.area W
      = (ENNReal.ofReal 4 * ENNReal.ofReal (1 / 4 : ℝ)) * S.area W := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    _ = ENNReal.ofReal 4 * (ENNReal.ofReal (1 / 4 : ℝ) * S.area W) := mul_assoc _ _ _
    _ ≤ ENNReal.ofReal 4 *
          (ENNReal.ofReal (2 * S_tot) * L₀.arclength (comp ∩ S.position ⁻¹' Metric.ball y R_clip)) :=
          mul_le_mul_right hquarter _
    _ = (ENNReal.ofReal 4 * ENNReal.ofReal (2 * S_tot)) *
          L₀.arclength (comp ∩ S.position ⁻¹' Metric.ball y R_clip) := (mul_assoc _ _ _).symm
    _ = ENNReal.ofReal (8 * S_tot) * L₀.arclength (comp ∩ S.position ⁻¹' Metric.ball y R_clip) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← mul_assoc]; norm_num

/-- **Trapped-area bound under a regular Gauss-tilt level**:
if an open low-tilt patch `U_low` has empty intersection with the preimage of the complement `B_both`
of finitely many pairwise-disjoint closed seam disks inside `Metric.ball c₀ R'`, and the clipping
sphere avoids `Metric.ball c₀ R'` while the seam level projects into those disks, then the area of
`U_low ∩ g₀ ⁻¹' Metric.ball c₀ R'` is at most `8 * S_tot` times the induced arclength of `L₀` in
`Metric.ball y R_clip`. -/
public theorem area_trapped_under_gauss_level_le
    {M E ι : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : ProperImmersedSurfaceSlice M E)
    {e₀ : Fin 2 → E} (he₀ : Orthonormal ℝ e₀)
    (L₀ : RegularMaterialScalarLevel S (S.gaussTilt e₀ (1 / 256)))
    (hL₀_val : L₀.value ∈ Ioo (1 / 128 : ℝ) (1 / 64))
    (comp : Set M) (U_amb : Set E)
    (hcomp_closed : IsClosed comp)
    (hcomp_open : IsOpen (comp ∩ S.position ⁻¹' U_amb))
    (y : E) {R_clip : ℝ} (_hR_clip : 0 < R_clip)
    (hcb_sub : Metric.closedBall y R_clip ⊆ U_amb)
    (c₀ : Submodule.span ℝ (range e₀)) {R' S_tot : ℝ} (_hR' : 0 < R') (hStot : 0 ≤ S_tot)
    (t_both : Finset ι) (p_both : ι → Submodule.span ℝ (range e₀)) (d_both : ι → ℝ)
    (hd_both : ∀ v ∈ t_both, 0 ≤ d_both v)
    (hpw : ∀ v ∈ t_both, ∀ w ∈ t_both, v ≠ w →
      Disjoint (Metric.closedBall (p_both v) (d_both v)) (Metric.closedBall (p_both w) (d_both w)))
    (hsum : (∑ v ∈ t_both, d_both v) ≤ S_tot)
    (hball_in : ∀ v ∈ t_both, Metric.closedBall (p_both v) (d_both v) ⊆ Metric.ball c₀ R')
    (hSph_avoid : ∀ z ∈ comp, S.position z ∈ Metric.sphere y R_clip →
      ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘ S.position) z ∉ Metric.ball c₀ R')
    (_hSeam_cov : (((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘ S.position) ''
        (S.position ⁻¹' Metric.closedBall y R_clip ∩
          S.gaussTilt e₀ (1 / 256) ⁻¹' {L₀.value})) ∩ Metric.ball c₀ R' ⊆
      ⋃ v ∈ t_both, Metric.closedBall (p_both v) (d_both v))
    (hEmpty :
      (comp ∩ S.position ⁻¹' Metric.ball y R_clip ∩
          {z | S.gaussTilt e₀ (1 / 256) z < L₀.value}) ∩
        ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘ S.position) ⁻¹'
          (Metric.ball c₀ R' \ ⋃ v ∈ t_both, Metric.closedBall (p_both v) (d_both v)) = ∅) :
    let P₀ := Submodule.span ℝ (range e₀)
    let g₀ := P₀.orthogonalProjectionOnto ∘ S.position
    let U_low := comp ∩ S.position ⁻¹' Metric.ball y R_clip ∩
      {z | S.gaussTilt e₀ (1 / 256) z < L₀.value}
    S.area (U_low ∩ g₀ ⁻¹' Metric.ball c₀ R') ≤
      ENNReal.ofReal (8 * S_tot) * L₀.arclength (S.position ⁻¹' Metric.ball y R_clip) := by
  intro P₀ g₀ U_low
  exact (area_trapped_under_gauss_level_le_in S he₀ L₀ hL₀_val.2 comp U_amb hcomp_closed hcomp_open
    y _hR_clip hcb_sub c₀ _hR' hStot t_both p_both d_both hd_both hpw hsum hball_in hSph_avoid
    hEmpty).trans (mul_le_mul_right (measure_mono inter_subset_right) _)

/-- Single-sheet projection using the seam coverage and arclength bound on
`comp` alone and an arbitrary level value below `1 / 64`.
Other sheets in the clipping ball may have unrelated tilt. -/
public theorem card_eq_one_on_U_low_of_area_lower_in_of_lt
    {M : Type} {E : Type*} {ι : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : ProperImmersedSurfaceSlice M E)
    {e₀ : Fin 2 → E} (he₀ : Orthonormal ℝ e₀)
    (L₀ : RegularMaterialScalarLevel S (S.gaussTilt e₀ (1 / 256)))
    (hL₀_val : L₀.value < 1 / 64)
    (comp : Set M) (U_amb : Set E)
    (hcomp_closed : IsClosed comp)
    (hcomp_open : IsOpen (comp ∩ S.position ⁻¹' U_amb))
    (y x₀ : E) {R_clip r R' R_i S_tot κ : ℝ}
    (hR_clip : 0 < R_clip) (hr : 0 < r) (hR' : 0 < R') (hStot : 0 ≤ S_tot)
    (hcb_sub : Metric.closedBall y R_clip ⊆ U_amb)
    (hr4_le : r / 4 ≤ R') (hRi : (51 / 50 : ℝ) * R' ≤ R_i)
    (hEmb_area : ∀ s ∈ Ioc (0 : ℝ) R_i,
      S.area.real (comp ∩ S.position ⁻¹' Metric.ball x₀ s) < Real.pi * (1 + 1 / 8) * s ^ 2)
    (t_both : Finset ι) (p_both : ι → Submodule.span ℝ (range e₀)) (d_both : ι → ℝ)
    (hd_both : ∀ v ∈ t_both, 0 ≤ d_both v)
    (hpw : ∀ v ∈ t_both, ∀ w ∈ t_both, v ≠ w →
      Disjoint (Metric.closedBall (p_both v) (d_both v)) (Metric.closedBall (p_both w) (d_both w)))
    (hsum : (∑ v ∈ t_both, d_both v) ≤ S_tot)
    (hsum_R' : (∑ v ∈ t_both, d_both v) ≤ R' / 100)
    (hball_in : ∀ v ∈ t_both,
      Metric.closedBall (p_both v) (d_both v) ⊆
        Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto x₀) R')
    (hSph_avoid : ∀ z ∈ comp, S.position z ∈ Metric.sphere y R_clip →
      ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘ S.position) z ∉
        Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto x₀) R')
    (hSeam_cov : (((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘ S.position) ''
        (comp ∩ S.position ⁻¹' Metric.closedBall y R_clip ∩
          S.gaussTilt e₀ (1 / 256) ⁻¹' {L₀.value})) ∩
        Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto x₀) R' ⊆
      ⋃ v ∈ t_both, Metric.closedBall (p_both v) (d_both v))
    (hArclength : L₀.arclength (comp ∩ S.position ⁻¹' Metric.ball y R_clip) ≤ ENNReal.ofReal (κ * r))
    (hArea_lo : ENNReal.ofReal ((1 / 2) * Real.pi * (r / 4) ^ 2) ≤
      S.area ((comp ∩ S.position ⁻¹' Metric.ball y R_clip ∩
        {z | S.gaussTilt e₀ (1 / 256) z < L₀.value}) ∩ S.position ⁻¹' Metric.ball x₀ (r / 4)))
    (hTrap_lt : 8 * S_tot * (κ * r) < (1 / 2) * Real.pi * (r / 4) ^ 2)
    (hInBall : ∀ z ∈ comp ∩ S.position ⁻¹' Metric.ball y R_clip ∩
        {z | S.gaussTilt e₀ (1 / 256) z < L₀.value},
      ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘ S.position) z ∈
        Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto x₀) R' \
          ⋃ v ∈ t_both, Metric.closedBall (p_both v) (d_both v) →
      S.position z ∈ Metric.ball x₀ ((51 / 50 : ℝ) * R')) :
    let P₀ := Submodule.span ℝ (range e₀)
    let g₀ := P₀.orthogonalProjectionOnto ∘ S.position
    let U_low := comp ∩ S.position ⁻¹' Metric.ball y R_clip ∩
      {z | S.gaussTilt e₀ (1 / 256) z < L₀.value}
    let B_both := Metric.ball (P₀.orthogonalProjectionOnto x₀) R' \
      ⋃ v ∈ t_both, Metric.closedBall (p_both v) (d_both v)
    (∀ w ∈ B_both, (U_low ∩ g₀ ⁻¹' {w}).Finite ∧ Nat.card ↥(U_low ∩ g₀ ⁻¹' {w}) = 1) ∧
      IsCoveringMapOn (U_low.domRestrict g₀) B_both ∧
      (∀ z ∈ U_low, g₀ z ∈ B_both → S.position z ∈ Metric.ball x₀ ((51 / 50 : ℝ) * R')) := by
  intro P₀ g₀ U_low B_both
  let c₀ := P₀.orthogonalProjectionOnto x₀
  let b_iso : P₀ ≃ₗᵢ[ℝ] ℂ := spanLinearIsometryEquivComplex he₀
  have hNonempty : ∃ z ∈ U_low, g₀ z ∈ B_both := by
    by_contra hnot
    push Not at hnot
    have hEmpty : U_low ∩ g₀ ⁻¹' B_both = ∅ := by
      ext z; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
      exact hnot z
    have hTrap := area_trapped_under_gauss_level_le_in S he₀ L₀ hL₀_val comp U_amb hcomp_closed
      hcomp_open y hR_clip hcb_sub c₀ hR' hStot t_both p_both d_both hd_both hpw hsum hball_in
      hSph_avoid hEmpty
    have hBall_sub : U_low ∩ S.position ⁻¹' Metric.ball x₀ (r / 4) ⊆
        U_low ∩ g₀ ⁻¹' Metric.ball c₀ R' := by
      rintro z ⟨hzU, hzB⟩
      refine ⟨hzU, ?_⟩
      change dist (P₀.orthogonalProjectionOnto (S.position z)) (P₀.orthogonalProjectionOnto x₀) < R'
      rw [dist_eq_norm, ← map_sub]
      calc ‖P₀.orthogonalProjectionOnto (S.position z - x₀)‖
          ≤ ‖S.position z - x₀‖ := P₀.norm_orthogonalProjectionOnto_apply_le _
        _ = dist (S.position z) x₀ := (dist_eq_norm _ _).symm
        _ < r / 4 := Metric.mem_ball.mp hzB
        _ ≤ R' := hr4_le
    have hle : ENNReal.ofReal ((1 / 2) * Real.pi * (r / 4) ^ 2) ≤
        ENNReal.ofReal (8 * S_tot * (κ * r)) := by
      calc ENNReal.ofReal ((1 / 2) * Real.pi * (r / 4) ^ 2)
          ≤ S.area (U_low ∩ S.position ⁻¹' Metric.ball x₀ (r / 4)) := hArea_lo
        _ ≤ S.area (U_low ∩ g₀ ⁻¹' Metric.ball c₀ R') := measure_mono hBall_sub
        _ ≤ ENNReal.ofReal (8 * S_tot) * L₀.arclength (comp ∩ S.position ⁻¹' Metric.ball y R_clip) := hTrap
        _ ≤ ENNReal.ofReal (8 * S_tot) * ENNReal.ofReal (κ * r) := mul_le_mul_right hArclength _
        _ = ENNReal.ofReal (8 * S_tot * (κ * r)) := (ENNReal.ofReal_mul (by linarith)).symm
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hTrap_lt).not_ge hle
  have hf_tilt : Continuous (S.gaussTilt e₀ (1 / 256)) :=
    (contDiff_gaussTiltScore e₀ (by norm_num)).continuous.comp
      (continuous_subtype_val.comp S.continuous_tangentPlane)
  have hg₀_cont : Continuous g₀ :=
    P₀.orthogonalProjectionOnto.continuous.comp S.proper.continuous
  have hU_open : IsOpen U_low := by
    have heq : U_low = (comp ∩ S.position ⁻¹' U_amb) ∩ S.position ⁻¹' Metric.ball y R_clip ∩
        {z | S.gaussTilt e₀ (1 / 256) z < L₀.value} := by
      ext z; simp only [U_low, mem_inter_iff, mem_preimage, mem_ofPred_eq]
      exact ⟨fun ⟨⟨hc, hb⟩, ht⟩ ↦ ⟨⟨⟨hc, hcb_sub (Metric.ball_subset_closedBall hb)⟩, hb⟩, ht⟩,
        fun ⟨⟨⟨hc, _⟩, hb⟩, ht⟩ ↦ ⟨⟨hc, hb⟩, ht⟩⟩
    rw [heq]
    exact (hcomp_open.inter (Metric.isOpen_ball.preimage S.proper.continuous)).inter
      (isOpen_lt hf_tilt continuous_const)
  have hcl_sub : closure U_low ⊆ comp ∩ S.position ⁻¹' Metric.closedBall y R_clip ∩
      {z | S.gaussTilt e₀ (1 / 256) z ≤ L₀.value} :=
    closure_minimal (fun z hz ↦ ⟨⟨hz.1.1, Metric.ball_subset_closedBall hz.1.2⟩,
        by change S.gaussTilt e₀ (1 / 256) z ≤ L₀.value; exact le_of_lt hz.2⟩)
      ((hcomp_closed.inter (Metric.isClosed_closedBall.preimage S.proper.continuous)).inter
        (isClosed_Iic.preimage hf_tilt))
  have hcl_comp : IsCompact (closure U_low) :=
    (S.proper.isCompact_preimage (isCompact_closedBall y R_clip)).of_isClosed_subset isClosed_closure
      (fun z hz ↦ (hcl_sub hz).1.2)
  have hB_open : IsOpen B_both :=
    Metric.isOpen_ball.sdiff (isClosed_biUnion_finset fun _ _ ↦ Metric.isClosed_closedBall)
  have hAvoid : Disjoint (g₀ '' frontier U_low) B_both := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨z, ⟨hz_cl, hz_ni⟩, rfl⟩ hzB
    obtain ⟨⟨hz_c, hz_cb⟩, hz_t⟩ := hcl_sub hz_cl
    by_cases hSph : S.position z ∈ Metric.sphere y R_clip
    · exact hSph_avoid z hz_c hSph hzB.1
    by_cases hLvl : S.gaussTilt e₀ (1 / 256) z = L₀.value
    · exact hzB.2 (hSeam_cov ⟨⟨z, ⟨⟨hz_c, hz_cb⟩, hLvl⟩, rfl⟩, hzB.1⟩)
    have hz_ball : S.position z ∈ Metric.ball y R_clip :=
      Metric.mem_ball.mpr (lt_of_le_of_ne (Metric.mem_closedBall.mp hz_cb)
        fun h ↦ hSph (Metric.mem_sphere.mpr h))
    have hz_lt : S.gaussTilt e₀ (1 / 256) z < L₀.value := lt_of_le_of_ne hz_t hLvl
    exact hz_ni (hU_open.interior_eq.symm ▸ (show z ∈ U_low from ⟨⟨hz_c, hz_ball⟩, hz_lt⟩))
  have hLocal : IsLocalHomeomorphOn g₀ U_low := by
    apply IsLocalHomeomorphOn.mk
    intro z hz
    obtain ⟨i, hi⟩ := S.cover z
    have hD := S.injective_fderiv_projection_of_gaussTilt_le he₀ (by norm_num)
      tilt_threshold_lt_one hi (hz.2.le.trans hL₀_val.le)
    have hDimP : Module.finrank ℝ P₀ = 2 := by
      simp only [P₀, finrank_span_eq_card he₀.linearIndependent, Fintype.card_fin]
    obtain ⟨e, hze, _, _, he_eq, _, _⟩ :=
      S.exists_local_C2_projection_chart P₀.orthogonalProjectionOnto hDimP hU_open isOpen_univ
        hz (mem_univ _) hi hD
    exact ⟨e, hze, fun x hx ↦ (he_eq hx).symm⟩
  obtain ⟨_, hCov, hFinR⟩ :=
    proper_and_finite_covering_of_open_patch_avoids_frontier hg₀_cont hU_open hcl_comp hB_open
      hAvoid hLocal
  have hFin (w : P₀) (hw : w ∈ B_both) : (U_low ∩ g₀ ⁻¹' {w}).Finite := by
    let eqv : ↥(U_low ∩ g₀ ⁻¹' {w}) ≃ ↥((U_low.domRestrict g₀) ⁻¹' {w}) :=
      { toFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, x.property.2⟩
        invFun := fun x ↦ ⟨x.val.val, x.val.property, x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let _ : Finite ↥((U_low.domRestrict g₀) ⁻¹' {w}) := hFinR w hw
    let _ : Finite ↥(U_low ∩ g₀ ⁻¹' {w}) := Finite.of_equiv _ eqv.symm
    exact Set.toFinite _
  have hCardOne := card_eq_one_on_punctured_ball P₀ b_iso hU_open
    (fun _ hz ↦ hz.1.1) hR' hRi hEmb_area t_both p_both d_both hd_both hpw hsum_R' hball_in
    hCov hFin hNonempty hInBall
  exact ⟨fun w hw ↦ ⟨hFin w hw, hCardOne w hw⟩, hCov, hInBall⟩

/-- The componentwise estimate with the original fixed tilt interval. -/
public theorem card_eq_one_on_U_low_of_area_lower_in
    {M : Type} {E : Type*} {ι : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : ProperImmersedSurfaceSlice M E)
    {e₀ : Fin 2 → E} (he₀ : Orthonormal ℝ e₀)
    (L₀ : RegularMaterialScalarLevel S (S.gaussTilt e₀ (1 / 256)))
    (hL₀_val : L₀.value ∈ Ioo (1 / 128 : ℝ) (1 / 64))
    (comp : Set M) (U_amb : Set E)
    (hcomp_closed : IsClosed comp)
    (hcomp_open : IsOpen (comp ∩ S.position ⁻¹' U_amb))
    (y x₀ : E) {R_clip r R' R_i S_tot κ : ℝ}
    (hR_clip : 0 < R_clip) (hr : 0 < r) (hR' : 0 < R') (hStot : 0 ≤ S_tot)
    (hcb_sub : Metric.closedBall y R_clip ⊆ U_amb)
    (hr4_le : r / 4 ≤ R') (hRi : (51 / 50 : ℝ) * R' ≤ R_i)
    (hEmb_area : ∀ s ∈ Ioc (0 : ℝ) R_i,
      S.area.real (comp ∩ S.position ⁻¹' Metric.ball x₀ s) < Real.pi * (1 + 1 / 8) * s ^ 2)
    (t_both : Finset ι) (p_both : ι → Submodule.span ℝ (range e₀)) (d_both : ι → ℝ)
    (hd_both : ∀ v ∈ t_both, 0 ≤ d_both v)
    (hpw : ∀ v ∈ t_both, ∀ w ∈ t_both, v ≠ w →
      Disjoint (Metric.closedBall (p_both v) (d_both v)) (Metric.closedBall (p_both w) (d_both w)))
    (hsum : (∑ v ∈ t_both, d_both v) ≤ S_tot)
    (hsum_R' : (∑ v ∈ t_both, d_both v) ≤ R' / 100)
    (hball_in : ∀ v ∈ t_both,
      Metric.closedBall (p_both v) (d_both v) ⊆
        Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto x₀) R')
    (hSph_avoid : ∀ z ∈ comp, S.position z ∈ Metric.sphere y R_clip →
      ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘ S.position) z ∉
        Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto x₀) R')
    (hSeam_cov : (((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘ S.position) ''
        (comp ∩ S.position ⁻¹' Metric.closedBall y R_clip ∩
          S.gaussTilt e₀ (1 / 256) ⁻¹' {L₀.value})) ∩
        Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto x₀) R' ⊆
      ⋃ v ∈ t_both, Metric.closedBall (p_both v) (d_both v))
    (hArclength : L₀.arclength (comp ∩ S.position ⁻¹' Metric.ball y R_clip) ≤ ENNReal.ofReal (κ * r))
    (hArea_lo : ENNReal.ofReal ((1 / 2) * Real.pi * (r / 4) ^ 2) ≤
      S.area ((comp ∩ S.position ⁻¹' Metric.ball y R_clip ∩
        {z | S.gaussTilt e₀ (1 / 256) z < L₀.value}) ∩ S.position ⁻¹' Metric.ball x₀ (r / 4)))
    (hTrap_lt : 8 * S_tot * (κ * r) < (1 / 2) * Real.pi * (r / 4) ^ 2)
    (hInBall : ∀ z ∈ comp ∩ S.position ⁻¹' Metric.ball y R_clip ∩
        {z | S.gaussTilt e₀ (1 / 256) z < L₀.value},
      ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘ S.position) z ∈
        Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto x₀) R' \
          ⋃ v ∈ t_both, Metric.closedBall (p_both v) (d_both v) →
      S.position z ∈ Metric.ball x₀ ((51 / 50 : ℝ) * R')) :
    let P₀ := Submodule.span ℝ (range e₀)
    let g₀ := P₀.orthogonalProjectionOnto ∘ S.position
    let U_low := comp ∩ S.position ⁻¹' Metric.ball y R_clip ∩
      {z | S.gaussTilt e₀ (1 / 256) z < L₀.value}
    let B_both := Metric.ball (P₀.orthogonalProjectionOnto x₀) R' \
      ⋃ v ∈ t_both, Metric.closedBall (p_both v) (d_both v)
    (∀ w ∈ B_both, (U_low ∩ g₀ ⁻¹' {w}).Finite ∧ Nat.card ↥(U_low ∩ g₀ ⁻¹' {w}) = 1) ∧
      IsCoveringMapOn (U_low.domRestrict g₀) B_both ∧
      (∀ z ∈ U_low, g₀ z ∈ B_both → S.position z ∈ Metric.ball x₀ ((51 / 50 : ℝ) * R')) :=
  card_eq_one_on_U_low_of_area_lower_in_of_lt S he₀ L₀ hL₀_val.2 comp U_amb hcomp_closed
    hcomp_open y x₀ hR_clip hr hR' hStot hcb_sub hr4_le hRi hEmb_area t_both p_both d_both
    hd_both hpw hsum hsum_R' hball_in hSph_avoid hSeam_cov hArclength hArea_lo hTrap_lt hInBall

/-- **Single-sheet multiplicity `m_g = 1` on `U_low` from trapped-area comparison**:
when `U_low` captures at least `(1/2) * π * (r/4)^2` area in `Metric.ball x₀ (r/4)` while the
trapped-area budget `8 * S_tot * (κ * r)` is strictly smaller, `U_low ∩ g₀ ⁻¹' B_both` is nonempty
and `g₀` restricts to a single-sheet covering map over `B_both`. -/
public theorem card_eq_one_on_U_low_of_area_lower
    {M : Type} {E : Type*} {ι : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : ProperImmersedSurfaceSlice M E)
    {e₀ : Fin 2 → E} (he₀ : Orthonormal ℝ e₀)
    (L₀ : RegularMaterialScalarLevel S (S.gaussTilt e₀ (1 / 256)))
    (hL₀_val : L₀.value ∈ Ioo (1 / 128 : ℝ) (1 / 64))
    (comp : Set M) (U_amb : Set E)
    (hcomp_closed : IsClosed comp)
    (hcomp_open : IsOpen (comp ∩ S.position ⁻¹' U_amb))
    (y x₀ : E) {R_clip r R' R_i S_tot κ : ℝ}
    (hR_clip : 0 < R_clip) (hr : 0 < r) (hR' : 0 < R') (hStot : 0 ≤ S_tot)
    (hcb_sub : Metric.closedBall y R_clip ⊆ U_amb)
    (hr4_le : r / 4 ≤ R') (hRi : (51 / 50 : ℝ) * R' ≤ R_i)
    (hEmb_area : ∀ s ∈ Ioc (0 : ℝ) R_i,
      S.area.real (comp ∩ S.position ⁻¹' Metric.ball x₀ s) < Real.pi * (1 + 1 / 8) * s ^ 2)
    (t_both : Finset ι) (p_both : ι → Submodule.span ℝ (range e₀)) (d_both : ι → ℝ)
    (hd_both : ∀ v ∈ t_both, 0 ≤ d_both v)
    (hpw : ∀ v ∈ t_both, ∀ w ∈ t_both, v ≠ w →
      Disjoint (Metric.closedBall (p_both v) (d_both v)) (Metric.closedBall (p_both w) (d_both w)))
    (hsum : (∑ v ∈ t_both, d_both v) ≤ S_tot)
    (hsum_R' : (∑ v ∈ t_both, d_both v) ≤ R' / 100)
    (hball_in : ∀ v ∈ t_both,
      Metric.closedBall (p_both v) (d_both v) ⊆
        Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto x₀) R')
    (hSph_avoid : ∀ z ∈ comp, S.position z ∈ Metric.sphere y R_clip →
      ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘ S.position) z ∉
        Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto x₀) R')
    (hSeam_cov : (((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘ S.position) ''
        (S.position ⁻¹' Metric.closedBall y R_clip ∩
          S.gaussTilt e₀ (1 / 256) ⁻¹' {L₀.value})) ∩
        Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto x₀) R' ⊆
      ⋃ v ∈ t_both, Metric.closedBall (p_both v) (d_both v))
    (hArclength : L₀.arclength (S.position ⁻¹' Metric.ball y R_clip) ≤ ENNReal.ofReal (κ * r))
    (hArea_lo : ENNReal.ofReal ((1 / 2) * Real.pi * (r / 4) ^ 2) ≤
      S.area ((comp ∩ S.position ⁻¹' Metric.ball y R_clip ∩
        {z | S.gaussTilt e₀ (1 / 256) z < L₀.value}) ∩ S.position ⁻¹' Metric.ball x₀ (r / 4)))
    (hTrap_lt : 8 * S_tot * (κ * r) < (1 / 2) * Real.pi * (r / 4) ^ 2)
    (hInBall : ∀ z ∈ comp ∩ S.position ⁻¹' Metric.ball y R_clip ∩
        {z | S.gaussTilt e₀ (1 / 256) z < L₀.value},
      ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto ∘ S.position) z ∈
        Metric.ball ((Submodule.span ℝ (range e₀)).orthogonalProjectionOnto x₀) R' \
          ⋃ v ∈ t_both, Metric.closedBall (p_both v) (d_both v) →
      S.position z ∈ Metric.ball x₀ ((51 / 50 : ℝ) * R')) :
    let P₀ := Submodule.span ℝ (range e₀)
    let g₀ := P₀.orthogonalProjectionOnto ∘ S.position
    let U_low := comp ∩ S.position ⁻¹' Metric.ball y R_clip ∩
      {z | S.gaussTilt e₀ (1 / 256) z < L₀.value}
    let B_both := Metric.ball (P₀.orthogonalProjectionOnto x₀) R' \
      ⋃ v ∈ t_both, Metric.closedBall (p_both v) (d_both v)
    (∀ w ∈ B_both, (U_low ∩ g₀ ⁻¹' {w}).Finite ∧ Nat.card ↥(U_low ∩ g₀ ⁻¹' {w}) = 1) ∧
      IsCoveringMapOn (U_low.domRestrict g₀) B_both ∧
      (∀ z ∈ U_low, g₀ z ∈ B_both → S.position z ∈ Metric.ball x₀ ((51 / 50 : ℝ) * R')) := by
  refine card_eq_one_on_U_low_of_area_lower_in S he₀ L₀ hL₀_val comp U_amb hcomp_closed hcomp_open
    y x₀ hR_clip hr hR' hStot hcb_sub hr4_le hRi hEmb_area t_both p_both d_both hd_both hpw hsum
    hsum_R' hball_in hSph_avoid ?_ ((measure_mono inter_subset_right).trans hArclength)
    hArea_lo hTrap_lt hInBall
  rintro w ⟨⟨z, ⟨⟨_, hz⟩, ht⟩, rfl⟩, hw⟩
  exact hSeam_cov ⟨⟨z, ⟨hz, ht⟩, rfl⟩, hw⟩

end LeanGeometry.Ilmanen1995
