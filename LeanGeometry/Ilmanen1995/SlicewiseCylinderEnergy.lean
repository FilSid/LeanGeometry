module

import LeanGeometry.Ilmanen1995.ProperAnnularRadius
import LeanGeometry.Ilmanen1995.UniformCurvature
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From the annular slice inequality to the full cylinder

Properness is used to justify spatial real integrals one slice at a
time. Their comparison with nonnegative integrals, together with
(7) and (8), gives time integrability and the scale-independent bound.
-/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem integrableOn_slice_ball (S : ProperImmersedSurfaceSlice M E)
    (y : E) (r : ℝ) {f : M → ℝ} (hf : Continuous f) :
    IntegrableOn f (S.position ⁻¹' Metric.ball y r) S.area := by
  let := S.area_compact_finite
  have hK := S.proper.isCompact_preimage (isCompact_closedBall y r)
  have hm : MeasurableSet (S.position ⁻¹' Metric.closedBall y r) :=
    (Metric.isClosed_closedBall.preimage S.proper.continuous).measurableSet
  exact (hf.continuousOn.integrableOn_compact' hK hm).mono_set
    (preimage_mono Metric.ball_subset_closedBall)

variable [T2Space M] [SecondCountableTopology M] [Nonempty M] [IsManifold IP ∞ M]

private theorem slice_energy_le_mean_curvature (S : ProperImmersedSurfaceSlice M E)
    (hReg : ContMDiff IP 𝓘(ℝ, E) ∞ S.position) (y : E)
    {r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D)
    (hArea : S.area (S.position ⁻¹' Metric.ball y (2*r)) ≤
      ENNReal.ofReal (gaussianBallGrowthConstant * D * (2*r)^2))
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞)) :
    let B := S.position ⁻¹' Metric.ball y r
    let A := ∫ x in B, S.secondFundamentalSq x ∂S.area
    0 ≤ A ∧ ENNReal.ofReal A = (∫⁻ x in B, ENNReal.ofReal (S.secondFundamentalSq x) ∂S.area) ∧
      ENNReal.ofReal A ≤
        (∫⁻ x in S.position ⁻¹' Metric.ball y (2*r),
          ENNReal.ofReal (‖S.meanCurvature x‖ ^ 2) ∂S.area) +
        ENNReal.ofReal (4 * Real.pi * G + 96 * gaussianBallGrowthConstant * D) := by
  intro B A
  have hi := integrableOn_slice_ball S y r S.continuous_secondFundamentalSq
  have h₀ : 0 ≤ᵐ[S.area.restrict B] S.secondFundamentalSq :=
    Eventually.of_forall S.secondFundamentalSq_nonneg
  refine ⟨integral_nonneg_of_ae h₀,ofReal_integral_eq_lintegral_ofReal hi h₀,?_⟩
  have hSmooth (i : ℕ) : ContDiffOn ℝ 3 (S.position ∘ S.inverse i) (S.charts i).target := by
    have hd := (hReg.comp_contMDiffOn (S.chartSmooth i)).of_le
      (by simp : (3 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    exact hd.contDiffOn.congr (fun _ hz ↦ congrArg S.position (S.inverse_eq i hz))
  have h := S.annular_curvatureEstimate_radius y (n := ∞) (by simp) hSmooth hReg hG hr
  have hC : 0 ≤ gaussianBallGrowthConstant := by unfold gaussianBallGrowthConstant; positivity
  have hM := ENNReal.toReal_mono ENNReal.ofReal_ne_top hArea
  rw [ENNReal.toReal_ofReal (by positivity)] at hM
  have hMass : 24 * r⁻¹ ^ 2 * S.area.real (S.position ⁻¹' Metric.ball y (2*r)) ≤
      96 * gaussianBallGrowthConstant * D := by
    refine (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 24 * r⁻¹ ^ 2)).trans_eq ?_
    field_simp
    ring
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [add_assoc]
  have hH := integrableOn_slice_ball S y (2*r) (S.continuous_meanCurvature.norm.pow 2)
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ (ENNReal.ofReal_le_ofReal (add_le_add le_rfl hMass)))
  exact (ofReal_integral_eq_lintegral_ofReal hH (Eventually.of_forall fun _ ↦ sq_nonneg _)).le

private theorem integrate_slice_energy {t r D : ℝ}
    (hD : 0 ≤ D) (G : ℕ) (A : ℝ → ℝ) (P : ℝ → ℝ≥0∞)
    (hA : ∀ s ∈ Ico (t-r^2) t, ENNReal.ofReal (A s) ≤ P s +
        ENNReal.ofReal (4 * Real.pi * G + 96 * gaussianBallGrowthConstant * D))
    (hP : (∫⁻ s in Ico (t-r^2) t, P s) ≤ ENNReal.ofReal (16 * Real.pi * Real.exp 1 * D * r^2)) :
    (∫⁻ s in Ico (t-r^2) t, ENNReal.ofReal (A s)) ≤
      ENNReal.ofReal (r^2 * (4 * Real.pi * G + integralCurvatureConstant * D)) := by
  let C := 4 * Real.pi * G + 96 * gaussianBallGrowthConstant * D
  have hg : 0 ≤ gaussianBallGrowthConstant := by unfold gaussianBallGrowthConstant; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  refine (setLIntegral_mono' measurableSet_Ico (g := fun s ↦ P s + ENNReal.ofReal C) hA).trans ?_
  rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ico, sub_sub_cancel]
  refine (add_le_add hP le_rfl).trans ?_
  rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold C integralCurvatureConstant
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg r) hg) hD]

private theorem slicewise_ball_energy_estimate {t r D : ℝ} (hr : 0 < r)
    (hD : 0 ≤ D) {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (μ : ℝ → Measure M) (F V : ℝ × M → E) (A₂ : ℝ × M → ℝ) (y : E)
    (hA : Measurable (fun s ↦ ∫⁻ x in (fun w ↦ F (s,w)) ⁻¹' Metric.ball y r,
      ENNReal.ofReal (A₂ (s,x)) ∂μ s))
    (hSlices : ∀ s ∈ Ico (t-r^2) t, ∃ S : ProperImmersedSurfaceSlice M E,
      S.position = (fun x ↦ F (s,x)) ∧ S.meanCurvature = (fun x ↦ V (s,x)) ∧ S.area = μ s ∧
      S.secondFundamentalSq = (fun x ↦ A₂ (s,x)) ∧ ContMDiff IP 𝓘(ℝ, E) ∞ S.position)
    (hMass : ∀ s ∈ Ico (t-r^2) t, μ s ((fun x ↦ F (s,x)) ⁻¹' Metric.ball y (2*r)) ≤
      ENNReal.ofReal (gaussianBallGrowthConstant * D * (2*r)^2))
    (hBudget : (∫⁻ s in Ico (t-r^2) t, ∫⁻ x in (fun z ↦ F (s,z)) ⁻¹' Metric.ball y (2*r),
      ENNReal.ofReal (‖V (s,x)‖ ^ 2) ∂μ s) ≤ ENNReal.ofReal (16 * Real.pi * Real.exp 1 * D * r^2)) :
    let A (s : ℝ) := ∫ x in (fun z ↦ F (s,z)) ⁻¹' Metric.ball y r, A₂ (s,x) ∂μ s
    (∀ s ∈ Ico (t-r^2) t, 0 ≤ A s) ∧
      AEStronglyMeasurable A (volume.restrict (Ico (t-r^2) t)) ∧
      (∫⁻ s in Ico (t-r^2) t, ENNReal.ofReal (A s)) ≤
        ENNReal.ofReal (r^2 * (4 * Real.pi * G + integralCurvatureConstant * D)) := by
  intro A
  let P (s : ℝ) := ∫⁻ x in (fun z ↦ F (s,z)) ⁻¹' Metric.ball y (2*r),
    ENNReal.ofReal (‖V (s,x)‖ ^ 2) ∂μ s
  have h (s : ℝ) (hs : s ∈ Ico (t-r^2) t) :
      0 ≤ A s ∧ ENNReal.ofReal (A s) = (∫⁻ x in (fun w ↦ F (s,w)) ⁻¹' Metric.ball y r,
        ENNReal.ofReal (A₂ (s,x)) ∂μ s) ∧
        ENNReal.ofReal (A s) ≤ P s +
          ENNReal.ofReal (4 * Real.pi * G + 96 * gaussianBallGrowthConstant * D) := by
    obtain ⟨S,hPos,hH,ha,hA₂,hReg⟩ := hSlices s hs
    have hArea : S.area (S.position ⁻¹' Metric.ball y (2*r)) ≤
        ENNReal.ofReal (gaussianBallGrowthConstant * D * (2*r)^2) := by
      simpa only [ha,hPos] using hMass s hs
    have hh := slice_energy_le_mean_curvature S hReg y hr hD hArea hG
    simp only [hPos,hA₂,hH,ha] at hh
    exact hh
  refine ⟨fun s hs ↦ (h s hs).1,?_,integrate_slice_energy hD G A P
    (fun s hs ↦ (h s hs).2.2) hBudget⟩
  refine hA.ennreal_toReal.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
  exact (congrArg ENNReal.toReal (h s hs).2.1.symm).trans (ENNReal.toReal_ofReal (h s hs).1)

end LeanGeometry.Ilmanen1995
