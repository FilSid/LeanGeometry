module

public import LeanGeometry.Ilmanen1995.UnrestrictedIntegralCurvature
import LeanGeometry.Ilmanen1995.AnnularLocalCurvatureEstimate
import LeanGeometry.Ilmanen1995.CurvatureSliceZoomTransport
import all LeanGeometry.Ilmanen1995.SlicewiseCylinderEnergy
import all LeanGeometry.Ilmanen1995.SlicewiseNativeGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The spatial step of Ilmanen (1995), Theorem 4

Following p. 11, apply the corrected (10) at outer radius two to the
rescaled slice. The two curvature energies are invariant under this
change of scale. The area bound is used only on the radii `[r, 2r]`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- Scale (10) to the physical balls with the same absorption parameter.
The twice-capped genus bound is on the unchanged material surface. -/
private theorem scaled_local_curvature_slice [Nonempty M]
    (S : ProperImmersedSurfaceSlice M E) (hReg : ContMDiff IP 𝓘(ℝ, E) ∞ S.position)
    (y : E) {r D ε : ℝ} (hr : 0 < r) (hD : 0 ≤ D) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hArea : ∀ R ∈ Icc r (2 * r), S.area (S.position ⁻¹' Metric.ball y R) ≤
      ENNReal.ofReal (gaussianBallGrowthConstant * D * R ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞)) :
    ENNReal.ofReal (1 - ε) *
        (∫⁻ x in S.position ⁻¹' Metric.ball y r, ENNReal.ofReal (S.secondFundamentalSq x) ∂S.area) ≤
      (∫⁻ x in S.position ⁻¹' Metric.ball y (2 * r),
        ENNReal.ofReal (‖S.meanCurvature x‖ ^ 2) ∂S.area) +
      ENNReal.ofReal (4 * Real.pi * G + 96 * gaussianBallGrowthConstant * D / ε) := by
  let T := S.parabolicZoom y hr
  have hSmooth (j : ℕ) : ContDiffOn ℝ 3 (S.position ∘ S.inverse j) (S.charts j).target := by
    have hd := (hReg.comp_contMDiffOn (S.chartSmooth j)).of_le
      (by simp : (3 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    exact hd.contDiffOn.congr (fun _ hz ↦ congrArg S.position (S.inverse_eq j hz))
  have hSmoothT (j : ℕ) : ContDiffOn ℝ 3 (T.position ∘ T.inverse j) (T.charts j).target :=
    ((hSmooth j).sub contDiffOn_const).const_smul _
  have hSq : ContDiff ℝ ∞ (fun z : E ↦ ‖r⁻¹ • (z - y) - (0 : E)‖ ^ 2) :=
    (((contDiff_id.sub contDiff_const).const_smul _).sub contDiff_const).norm_sq ℝ
  have hρ : ContMDiff IP IR ∞ (fun x ↦ ‖T.position x - 0‖ ^ 2) :=
    hSq.contMDiff.comp hReg
  have hC : 0 ≤ gaussianBallGrowthConstant := by unfold gaussianBallGrowthConstant; positivity
  have hπ := Real.pi_pos
  have hAreaT (u : ℝ) (hu : 1 ≤ u) (hu' : u ≤ 2) :
      T.area (T.position ⁻¹' Metric.ball 0 u) ≤
        ENNReal.ofReal (Real.pi * (gaussianBallGrowthConstant * D / Real.pi) * u ^ 2) := by
    have hru : r * u ∈ Icc r (2 * r) :=
      ⟨le_mul_of_one_le_right hr.le hu,
        by rw [mul_comm r]; exact mul_le_mul_of_nonneg_right hu' hr.le⟩
    change T.area (T.preimageBall u) ≤ _
    rw [S.materialArea_ball_origin_parabolicZoom y hr]
    refine (mul_le_mul_right (hArea _ hru) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    field_simp
  have h := T.sharp_localCurvatureEstimate_Icc 0 (n := ∞) (by simp) one_lt_two
    (show 0 ≤ gaussianBallGrowthConstant * D / Real.pi by positivity) hε hε₁ hAreaT hSmoothT hρ hG
  have hgenus :
      8 * Real.pi * ((G : ℝ) / 2) -
        8 * Real.pi * ((ConnectedComponents.mk '' (T.position ⁻¹' Metric.ball 0 1)).ncard : ℝ)
      ≤ 4 * Real.pi * G := by
    refine (sub_le_self _ (by positivity)).trans_eq ?_
    ring
  have herr : 24 * Real.pi * (gaussianBallGrowthConstant * D / Real.pi) * 2 ^ 2 /
      (ε * (2 - 1) ^ 2) = 96 * gaussianBallGrowthConstant * D / ε := by
    field_simp
    ring
  rw [add_assoc, herr] at h
  have hbound := h.trans (add_le_add le_rfl (add_le_add hgenus le_rfl))
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hA := S.curvatureEnergyMeasure_ball_origin_parabolicZoom y hr 1
  rw [mul_one, T.curvatureEnergyMeasure_apply measurableSet_ball,
    S.curvatureEnergyMeasure_apply measurableSet_ball,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_slice_ball T 0 1 T.continuous_secondFundamentalSq)
      (Eventually.of_forall T.secondFundamentalSq_nonneg)] at hA
  have hH := S.meanCurvatureEnergyMeasure_ball_origin_parabolicZoom y hr 2
  rw [mul_comm r, T.meanCurvatureEnergyMeasure_ball_origin,
    S.meanCurvatureEnergyMeasure_apply measurableSet_ball] at hH
  rw [← hA, ← hH, ← ENNReal.ofReal_mul (sub_nonneg.mpr hε₁)]
  exact (ENNReal.ofReal_le_ofReal hbound).trans ENNReal.ofReal_add_le

/-- The scaled local estimate at any proper immersed time of a smooth flow.
Only the spatial hypotheses at this time enter, including the area ratios
on the closed interval of radii from `r` to `2 * r`. -/
public theorem scaled_local_curvature_of_smoothFlowArea
    (F : ℝ × M → E) {I : Set ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (I ×ˢ univ))
    {s : ℝ} (hs : s ∈ I)
    (hImm : ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hProper : IsProperMap (fun x ↦ F (s, x))) (y : E) {r D ε : ℝ}
    (hr : 0 < r) (hD : 0 ≤ D) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hArea : ∀ R ∈ Icc r (2 * r), smoothFlowArea F hF s ((fun x ↦ F (s, x)) ⁻¹' Metric.ball y R) ≤
      ENNReal.ofReal (gaussianBallGrowthConstant * D * R ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞)) :
    ENNReal.ofReal (1 - ε) * smoothFlowBallLIntegral F hF y r s ≤
      (∫⁻ x in (fun w ↦ F (s, w)) ⁻¹' Metric.ball y (2 * r),
        ENNReal.ofReal (‖materialImmersionMeanCurvature (fun w ↦ F (s, w)) x‖ ^ 2)
          ∂smoothFlowArea F hF s) +
        ENNReal.ofReal (4 * Real.pi * G + 96 * gaussianBallGrowthConstant * D / ε) := by
  cases isEmpty_or_nonempty M with
  | inl _ =>
    simp [smoothFlowBallLIntegral, Measure.eq_zero_of_isEmpty (smoothFlowArea F hF s)]
  | inr _ =>
    have hReg := contMDiff_nativeFlowSlice hF s hs
    obtain ⟨S, hP, hH, hμ, hA⟩ := exists_native_proper_slice (fun x ↦ F (s, x))
      (hReg.of_le (by simp)) hImm hProper _ (smoothFlowArea_spec F hF hs)
    have h := scaled_local_curvature_slice S (by rwa [hP]) y hr hD hε hε₁
      (by rwa [hP, hμ]) hG
    rw [hP, hH, hμ, hA] at h
    exact h

end LeanGeometry.Ilmanen1995
