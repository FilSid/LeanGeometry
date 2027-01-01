module

public import LeanGeometry.Ilmanen1995.NativeIntegralCurvature
public import LeanGeometry.Ilmanen1995.GaussianVagueLimit
import all LeanGeometry.Ilmanen1995.SlicewiseNativeGeometry
import LeanGeometry.Ilmanen1995.ImmersedSurfaceAreaMultiplicity
import LeanGeometry.Ilmanen1995.GaussianAreaDensity
import LeanGeometry.Ilmanen1995.GaussianBlowupDensity
import LeanGeometry.Ilmanen1995.GaussianPoleContinuity
import Mathlib.Tactic.Positivity

/-! # Material multiplicity and earlier Gaussian mass

For the embeddedness step in Ilmanen (1995), p. 27, Step 1, compare the number
of sheets at a point with the Gaussian mass at any earlier time using (2) and (6).
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- The area density of a single proper immersed slice at any center is the
number of material preimages. This also applies at the initial time. -/
public theorem tendsto_normalized_smoothFlowArea_ball
    (F : ℝ × M → E) {I : Set ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (I ×ˢ univ)) {s : ℝ} (hs : s ∈ I)
    (hImm : ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : IsProperMap (fun x ↦ F (s,x))) (y : E) :
    Tendsto (fun r : ℝ ↦ ((smoothFlowArea F hF s).map (fun x ↦ F (s,x))).real
      (Metric.ball y r) / (Real.pi * r^2)) (𝓝[>] 0)
      (𝓝 (Nat.card ↥((fun x ↦ F (s,x)) ⁻¹' {y}) : ℝ)) := by
  cases isEmpty_or_nonempty M with
  | inl h =>
    simp [Measure.eq_zero_of_isEmpty, measureReal_def]
  | inr h =>
    obtain ⟨S,hP,_,hμ,_⟩ := exists_native_proper_slice (fun x ↦ F (s,x))
      ((contMDiff_nativeFlowSlice hF s hs).of_le (by simp)) hImm hProper _
      (smoothFlowArea_spec F hF hs)
    have hlim := S.tendsto_normalized_varifoldMass_ball y
    rw [S.surfaceVarifoldMass_eq,hP,hμ] at hlim
    exact hlim

/-- At a regular flow time the number of sheets at a point is bounded by
every earlier Gaussian mass with that spacetime pole. The pole times used
for monotonicity approach the given time from above. -/
public theorem fiber_card_le_surfaceGaussianMass [Nonempty M]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ z : E, ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball z q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < T) (y : E) :
    (Nat.card ↥((fun x ↦ F (b,x)) ⁻¹' {y}) : ℝ) ≤
      surfaceGaussianMass ((smoothFlowArea F hF a).map (fun x ↦ F (a,x))) y b a := by
  have hbt : b ∈ Ico 0 T := ⟨ha.trans hab.le,hb⟩
  have hArea := all_center_growth_of_slicewise_proper_flow F hF hImm hProper hFlow
    hD hInitial (ha.trans_lt (hab.trans hb)) b hbt y
  have hC : 0 ≤ gaussianBallGrowthConstant * D := by
    unfold gaussianBallGrowthConstant
    positivity
  have hcount := tendsto_surfaceGaussianMass_of_area_density _ y b hC hArea
    (tendsto_normalized_smoothFlowArea_ball F hF hbt (hImm b hbt) (hProper b hbt) y)
  have hmono := surfaceGaussianMass_of_slicewise_proper_flow F hF hImm hProper hFlow y hD
    (hInitial y)
  have hI := (hmono (a + 4 * (b - a))).2 a
    ⟨ha,lt_min (hab.trans hb) (lt_add_of_pos_right _ (mul_pos (by norm_num) (sub_pos.mpr hab)))⟩
  have hq : Tendsto (fun r : ℝ ↦ b + r^2) (𝓝[>] 0) (𝓝 b) := by
    have hr : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hr.pow 2).const_add b
  have hlim := tendsto_surfaceGaussianMass_pole hab hI.2 tendsto_const_nhds hq
  apply le_of_tendsto_of_tendsto hcount hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hbr : b < b + r^2 := lt_add_of_pos_right _ (sq_pos_of_pos hr)
  exact (hmono (b + r^2)).1 ⟨ha,lt_min (hab.trans hb) (hab.trans hbr)⟩
    ⟨hbt.1,lt_min hb hbr⟩ hab.le

end LeanGeometry.Ilmanen1995
