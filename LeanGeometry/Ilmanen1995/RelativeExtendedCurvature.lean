module

public import LeanGeometry.Ilmanen1995.RelativeCutCurvatureIntegrals
public import LeanGeometry.Ilmanen1995.CompactSurfaceGenus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Extended-valued curvature energies on the original outer material ball -/

namespace LeanGeometry.Ilmanen1995.RelativeImmersedSurfaceSlice

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {y : E} {R : ℝ} (S : RelativeImmersedSurfaceSlice M E y R)

/-- The centered area ratio of the original material immersion, over the
positive radii through the open outer ball. It counts material sheets. -/
@[expose] public noncomputable def radialAreaRatio : ℝ≥0∞ :=
  ⨆ s : {s : ℝ // 0 < s ∧ s ≤ R},
    S.area (S.position ⁻¹' Metric.ball y s.val) / ENNReal.ofReal (Real.pi * s.val ^ 2)

/-- If the actual centered area ratio is finite then its real value is
the original material area bound at every allowed radius. -/
public theorem area_le_radialAreaRatio_toReal (hD : S.radialAreaRatio ≠ ⊤)
    {s : ℝ} (hs : 0 < s) (hsR : s ≤ R) :
    S.area (S.position ⁻¹' Metric.ball y s) ≤
      ENNReal.ofReal (Real.pi * S.radialAreaRatio.toReal * s ^ 2) := by
  have hDen : 0 < Real.pi * s ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos hs)
  have h := le_iSup (fun v : {s : ℝ // 0 < s ∧ s ≤ R} ↦
      S.area (S.position ⁻¹' Metric.ball y v.val) / ENNReal.ofReal (Real.pi * v.val ^ 2))
    ⟨s,hs,hsR⟩
  have h' := (ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr hDen)
    ENNReal.ofReal_ne_top).mp h
  change S.area (S.position ⁻¹' Metric.ball y s) ≤
    S.radialAreaRatio * ENNReal.ofReal (Real.pi * s ^ 2) at h'
  calc
    _ ≤ S.radialAreaRatio * ENNReal.ofReal (Real.pi * s ^ 2) := h'
    _ = ENNReal.ofReal S.radialAreaRatio.toReal * ENNReal.ofReal (Real.pi * s ^ 2) :=
      congrArg (fun d ↦ d * ENNReal.ofReal (Real.pi * s ^ 2)) (ENNReal.ofReal_toReal hD).symm
    _ = _ := by
      rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      congr 1
      ring

variable [T2Space M] [BorelSpace M] [LocallyCompactSpace M] [FiniteDimensional ℝ E]

private theorem inner_curvature_integrable_nonnegative (hR : 1 < R) :
    let B := S.position ⁻¹' Metric.ball y 1
    IntegrableOn S.secondFundamentalSq B S.area ∧ 0 ≤ᵐ[S.area.restrict B] S.secondFundamentalSq := by
  let a := (1 + R) / 2
  have ha : 1 < a := by dsimp [a]; linarith
  have haR : a < R := by dsimp [a]; linarith
  have ha₀ : 0 ≤ a := zero_lt_one.le.trans ha.le
  obtain ⟨T,hT,hCharts,hInverse,_⟩ := S.exists_properCutGraphSlice ha₀ haR
  let : MeasurableSpace (WithLp 2 (E × ℝ)) := borel _
  let : BorelSpace (WithLp 2 (E × ℝ)) := ⟨rfl⟩
  have hInt := T.integrableOn_secondFundamentalSq_of_subset_isCompact
    (Metric.ball_subset_closedBall (x := orthogonalInclusion y) (ε := 1))
    (isCompact_closedBall (orthogonalInclusion y) 1)
  have hEq := S.cutGraph_openBall_area_curvature_integrals_eq T hT hCharts hInverse ha₀ ha
  have hA := (S.cutGraph_curvatures_eqOn T hT hCharts hInverse).2
  have hB : MeasurableSet (S.position ⁻¹' Metric.ball y 1) :=
    (Metric.isOpen_ball.preimage S.continuous_position).measurableSet
  refine ⟨hEq.2.2.2.1.mp hInt,?_⟩
  filter_upwards [ae_restrict_mem (μ := S.area) hB] with x hx
  rw [← hA (preimage_mono (Metric.ball_subset_ball ha.le) hx)]
  exact T.secondFundamentalSq_nonneg x

set_option maxHeartbeats 500000 in
/-- Convert the real finite-energy estimate on the original material
immersion to its nonnegative extended-valued form. The finite premise
is used at the actual centered area ratio and actual twice-genus, and
the three possible infinite right-hand terms are treated directly. -/
public theorem curvatureEstimate_extended_of_finiteEstimate
    {ε : ℝ} (hR : 1 < R) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hFinite : ∀ D : ℝ, 0 ≤ D →
      (∀ s : ℝ, 0 < s → s ≤ R →
        S.area (S.position ⁻¹' Metric.ball y s) ≤ ENNReal.ofReal (Real.pi * D * s ^ 2)) →
      ∀ G : ℕ, materialTwiceCappedGenus 2 (univ : Set M) ≤ (G : ℕ∞) →
      IntegrableOn (fun x ↦ ‖S.meanCurvature x‖ ^ 2) (S.position ⁻¹' Metric.ball y R) S.area →
      (1 - ε) * (∫ x in S.position ⁻¹' Metric.ball y 1, S.secondFundamentalSq x ∂S.area) ≤
        (∫ x in S.position ⁻¹' Metric.ball y R, ‖S.meanCurvature x‖ ^ 2 ∂S.area) +
        4 * Real.pi * (G : ℝ) -
        8 * Real.pi * (ConnectedComponents.mk '' (S.position ⁻¹' Metric.ball y 1)).ncard +
        24 * Real.pi * D * R ^ 2 / (ε * (R - 1) ^ 2)) :
    let B := S.position ⁻¹' Metric.ball y 1
    let B' := S.position ⁻¹' Metric.ball y R
    ENNReal.ofReal (1 - ε) * (∫⁻ x in B, ENNReal.ofReal (S.secondFundamentalSq x) ∂S.area) +
      ENNReal.ofReal (8 * Real.pi * (ConnectedComponents.mk '' B).ncard) ≤
      (∫⁻ x in B', ENNReal.ofReal (‖S.meanCurvature x‖ ^ 2) ∂S.area) +
      ENNReal.ofReal (4 * Real.pi) * ENat.toENNReal (materialTwiceCappedGenus 2 (univ : Set M)) +
      ENNReal.ofReal (24 * Real.pi * R ^ 2 / (ε * (R - 1) ^ 2)) * S.radialAreaRatio := by
  intro B B'
  let g₂ := materialTwiceCappedGenus 2 (univ : Set M)
  let c := (ConnectedComponents.mk '' B).ncard
  let C := 24 * Real.pi * R ^ 2 / (ε * (R - 1) ^ 2)
  let μ := S.area.restrict B'
  let H₂ (x : M) := ‖S.meanCurvature x‖ ^ 2
  let h₂ := ∫⁻ x, ENNReal.ofReal (H₂ x) ∂μ
  change ENNReal.ofReal (1 - ε) * (∫⁻ x in B, ENNReal.ofReal (S.secondFundamentalSq x) ∂S.area) +
    ENNReal.ofReal (8 * Real.pi * c) ≤ h₂ + ENNReal.ofReal (4 * Real.pi) * ENat.toENNReal g₂ +
      ENNReal.ofReal C * S.radialAreaRatio
  have hC : 0 < C := by
    dsimp only [C]
    have hRp : 0 < R := zero_lt_one.trans hR
    have hR' : 0 < R - 1 := sub_pos.mpr hR
    positivity
  by_cases hInf : h₂ = ⊤
  · simp only [hInf, top_add, le_top]
  by_cases hGInf : g₂ = ⊤
  · have h₄ : ENNReal.ofReal (4 * Real.pi) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
    simp only [hGInf, ENat.toENNReal_top, ENNReal.mul_top h₄, add_top, top_add, le_top]
  by_cases hDInf : S.radialAreaRatio = ⊤
  · simp only [hDInf, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hC), add_top, le_top]
  let G := g₂.toNat
  let D := S.radialAreaRatio.toReal
  have hG : (G : ℕ∞) = g₂ := ENat.natCast_toNat_eq_self.mpr hGInf
  have hCont : Continuous S.meanCurvature :=
    continuous_materialMeanCurvature _ _ _ _ S.inverse_eq S.transitions
      (fun j ↦ (S.smooth j).of_le (by decide)) S.frameIndependent
  have hPos : 0 ≤ᵐ[μ] H₂ := Eventually.of_forall fun x ↦ sq_nonneg _
  have hH : IntegrableOn H₂ B' S.area :=
    ⟨(hCont.norm.pow 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hPos).2 (lt_top_iff_ne_top.mpr hInf)⟩
  obtain ⟨hA,hAPos⟩ := S.inner_curvature_integrable_nonnegative hR
  have h := hFinite D ENNReal.toReal_nonneg (fun _ hs hsR ↦ S.area_le_radialAreaRatio_toReal hDInf hs hsR)
    G hG.ge hH
  let lhs := ∫ x in B, S.secondFundamentalSq x ∂S.area
  let rhs := ∫ x in B', H₂ x ∂S.area
  have hDform : 24 * Real.pi * D * R ^ 2 / (ε * (R - 1) ^ 2) = C * D := by
    dsimp only [C]
    ring
  have hReal : (1 - ε) * lhs + 8 * Real.pi * c ≤ rhs + (4 * Real.pi) * G + C * D := by
    change (1 - ε) * lhs ≤ rhs + 4 * Real.pi * G - 8 * Real.pi * c +
      24 * Real.pi * D * R ^ 2 / (ε * (R - 1) ^ 2) at h
    rw [hDform] at h
    linarith only [h]
  have hLhs : 0 ≤ lhs := integral_nonneg_of_ae hAPos
  have hRhs : 0 ≤ rhs := integral_nonneg_of_ae hPos
  have hC₀ : 0 ≤ 8 * Real.pi * (c : ℝ) := by positivity
  have hG₀ : 0 ≤ (4 * Real.pi) * (G : ℝ) := by positivity
  have hD₀ : 0 ≤ C * D := mul_nonneg hC.le ENNReal.toReal_nonneg
  have hE := ENNReal.ofReal_le_ofReal hReal
  rw [ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hε₁) hLhs) hC₀,
    ENNReal.ofReal_add (add_nonneg hRhs hG₀) hD₀, ENNReal.ofReal_add hRhs hG₀,
    ENNReal.ofReal_mul (sub_nonneg.mpr hε₁), ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * Real.pi),
    ENNReal.ofReal_mul hC.le] at hE
  have Hfin : ENNReal.ofReal rhs = h₂ := ofReal_integral_eq_lintegral_ofReal hH hPos
  have Afin : ENNReal.ofReal lhs = ∫⁻ x in B, ENNReal.ofReal (S.secondFundamentalSq x) ∂S.area :=
    ofReal_integral_eq_lintegral_ofReal hA hAPos
  rw [Afin,Hfin,ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hDInf,
    ← ENat.toENNReal_coe, hG] at hE
  exact hE

end LeanGeometry.Ilmanen1995.RelativeImmersedSurfaceSlice
