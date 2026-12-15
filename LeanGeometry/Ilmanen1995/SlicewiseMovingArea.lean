module

public import LeanGeometry.Ilmanen1995.SlicewiseMassOscillation
public import LeanGeometry.Ilmanen1995.SlicewiseCylinderBounds
public import LeanGeometry.Ilmanen1995.NormalizedAreaLimit
import all LeanGeometry.Ilmanen1995.MovingWindowOscillation
import LeanGeometry.Ilmanen1995.VagueCompactness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Moving observation times from one reference limit at −1 -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Huisken1990
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Ball budget for every spatial renormalization about the given
center. Only the centered initial area ratio is used. -/
public theorem centered_area_rescale_of_slicewise_proper_flow
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (hT : 0 < T) {s : ℝ} (hs : s ∈ Ico 0 T) {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    parabolicAreaRescale y k ((smoothFlowArea F hF s).map (fun x ↦ F (s,x)))
      (Metric.ball 0 R) ≤ ENNReal.ofReal (gaussianBallGrowthConstant*D*R^2) := by
  have hA := (area_and_meanCurvature_of_slicewise_proper_flow F hF hImm hProper hFlow y hD hInitial
    (Real.sqrt_pos.mpr hT) (by rw [Real.sq_sqrt hT.le]; exact sub_nonneg.mpr le_rfl)
    le_rfl).1 s hs (k*R) (mul_pos hk hR)
  rw [parabolicAreaRescale_ball y 0 hk,smul_zero,add_zero,
    Measure.map_apply (hProper s hs).continuous.measurable Metric.isOpen_ball.measurableSet]
  refine (mul_le_mul_right hA _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  field_simp

omit [FiniteDimensional ℝ E] in
private theorem normalized_zoom_identity (y : E) (T : ℝ) {k : ℝ} (hp : 0 < k)
    (μ : ℝ → Measure E) (t : ℝ) :
    normalizedNegativeArea (parabolicAreaFlowRescale y T k μ) t =
      parabolicAreaRescale y (Real.sqrt (T-(T+k^2*t))) (μ (T+k^2*t)) := by
  rw [normalizedNegativeArea,parabolicAreaFlowRescale,parabolicAreaRescale_zero_comp]
  rw [show T-(T+k^2*t) = k^2*(-t) by ring,
    Real.sqrt_mul (sq_nonneg k),Real.sqrt_sq hp.le]

/-- Convergence at one time determines the normalized mass even at
moving negative times, uniformly bounded away from zero and −∞. -/
public theorem normalized_area_moving_of_slicewise_proper_flow [Nonempty M]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (hT : 0 < T) (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0))
    {ν : Measure E} [ν.Regular]
    (hν : VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (k j)
      (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x))) (-1)) atTop ν)
    {u v : ℝ} (hv : v < 0) {t : ℕ → ℝ} (hw : ∀ᶠ j in atTop, t j ∈ Icc u v) :
    VagueMeasureTendsto (fun j ↦ normalizedNegativeArea (parabolicAreaFlowRescale y T (k j)
      (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x)))) (t j)) atTop ν := by
  let m := (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x)))
  let X (j : ℕ) := parabolicAreaFlowRescale y T (k j) m
  have hm := tendsto_moving_time_left (T := T) hv hp hz hw
  refine vagueMeasureTendsto_normalizedNegativeArea_moving X t hν ?_ ?_
  · intro A hA
    obtain ⟨R,hR,hs⟩ := hA.isBounded.subset_ball_lt 0 (0:E)
    let C := (gaussianBallGrowthConstant*D*R^2).toNNReal
    refine ⟨max C (ν A).toNNReal,?_,?_⟩
    · filter_upwards [hm.eventually (Ioo_mem_nhdsLT hT)] with j hj
      dsimp only [X]
      rw [normalized_zoom_identity y T (hp j)]
      exact ((measure_mono hs).trans (centered_area_rescale_of_slicewise_proper_flow
        F hF hImm hProper hFlow y hD hInitial hT (Ioo_subset_Ico_self hj)
        (Real.sqrt_pos.mpr (sub_pos.mpr hj.2)) hR)).trans (ENNReal.coe_le_coe.mpr (le_max_left _ _))
    · exact (ENNReal.coe_toNNReal hA.measure_lt_top.ne).symm.trans_le
        (ENNReal.coe_le_coe.mpr (le_max_right _ _))
  intro f hf hc
  obtain ⟨hZ,hZ₀,hψ⟩ := normalized_mass_oscillation_of_slicewise_proper_flow
    F hF hImm hProper hFlow y hD hInitial hT
  have ht : ∀ᶠ j in atTop, t j ∈ Icc (min u (-1)) (max v (-1)) :=
    hw.mono fun _ h ↦ ⟨(min_le_left _ _).trans h.1,h.2.trans (le_max_left _ _)⟩
  have href : ∀ᶠ _ : ℕ in atTop, (-1:ℝ) ∈ Icc (min u (-1)) (max v (-1)) :=
    .of_forall fun _ ↦ ⟨min_le_right _ _,le_max_right _ _⟩
  have hl := tendsto_signed_test_moving hT hD hZ (fun s hs ↦ (hZ₀ _ hs).1)
    (hψ f hf hc) (max_lt hv (by norm_num)) hp hz ht href
  refine hl.congr' (.of_forall fun j ↦ ?_)
  dsimp only [X]
  rw [← normalized_zoom_identity y T (hp j) m (t j),
    ← normalized_zoom_identity y T (hp j) m (-1),normalizedNegativeArea_neg_one]

end LeanGeometry.Ilmanen1995
