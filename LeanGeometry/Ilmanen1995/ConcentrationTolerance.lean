module

public import LeanGeometry.Ilmanen1995.Theorem1Exhaustion
import LeanGeometry.Ilmanen1995.SlicewiseArea
import LeanGeometry.Ilmanen1995.GaussianBlowupDensity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Selecting a smaller concentration threshold before choosing the atlas

The upper bound used to choose a discrete set may be enlarged. The
Gaussian density of the prescribed limit still satisfies the original
area ratio bound, independently of this choice.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold

/-- A deterministic area bound giving concentration threshold at most ε. -/
@[expose] public noncomputable def thresholdParameter (D ε : ℝ) : ℝ :=
  max D (Real.pi / ε^2)

public theorem branchedConcentrationThreshold_le_tolerance (D : ℝ) {ε : ℝ} (he : 0 < ε) :
    branchedConcentrationThreshold (thresholdParameter D ε) ≤ ε := by
  let L := thresholdParameter D ε
  have hL : Real.pi / ε^2 ≤ L := le_max_right _ _
  have hL' : 0 < L := lt_of_lt_of_le (by positivity) hL
  let u := 16 * (max L 0 + 1)
  have hu : 1 ≤ u := by unfold u; linarith [le_max_right L (0:ℝ)]
  have hLu : L ≤ u := by unfold u; linarith [le_max_left L (0:ℝ)]
  have hc : L ≤ u^3 := hLu.trans (le_self_pow₀ hu (by norm_num))
  have ht := branchedConcentrationThreshold_sq_lt L L le_rfl
  have hE : Real.pi / 16 / u^3 ≤ ε^2 := by
    rw [div_le_iff₀ (hL'.trans_le hc)]
    have ha := (div_le_iff₀ (sq_pos_of_pos he)).mp (hL.trans hc)
    nlinarith only [ha,Real.pi_pos]
  exact le_of_sq_le_sq (ht.le.trans hE) he.le

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

section
variable {M E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (F : ℝ × M → E) {D : ℝ}
    (hSix : ∀ z : E, ∀ q > 0,
      (∫⁻ w in ball z q, (Nat.card ↥((fun x ↦ F (0, x)) ⁻¹' {w}) : ℝ≥0∞) ∂μHE[2]) ≤
        ENNReal.ofReal (D * Real.pi * q ^ 2))

include hSix in
/-- Apply the selection theorem at the smaller threshold without
changing the measured initial surface. -/
public theorem counted_area_at_threshold_parameter (ε : ℝ) :
    ∀ z : E, ∀ q > 0,
      (∫⁻ w in ball z q, (Nat.card ↥((fun x ↦ F (0, x)) ⁻¹' {w}) : ℝ≥0∞) ∂μHE[2]) ≤
        ENNReal.ofReal (thresholdParameter D ε * Real.pi * q ^ 2) := by
  intro z q hq
  refine (hSix z q hq).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left D _) Real.pi_pos.le) (sq_nonneg _)

end

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s, x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hSix : ∀ z : E, ∀ q > 0,
      (∫⁻ w in ball z q, (Nat.card ↥((fun x ↦ F (0, x)) ⁻¹' {w}) : ℝ≥0∞) ∂μHE[2]) ≤
        ENNReal.ofReal (D * Real.pi * q ^ 2))

include hImm hProper hFlow hD hSix in
/-- Recover the original sharp density bound for any integral selection,
including a selection using a smaller concentration threshold. -/
public theorem HasIntegralGaussianBlowup.density_le_of_counted_area [Nonempty M]
    (hT : 0 < T) {ν : ℝ → Measure E} {W : Measure (SurfaceVarifoldPoint E)}
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E} {d : ℝ}
    (h : HasIntegralGaussianBlowup
      (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x))) y T ν W A θ τ P d) :
    d ≤ D := by
  have ht : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  have hArea := (smoothFlowArea_eq_lintegral_fiber_card F hF ht (hImm 0 ht) (hProper 0 ht)).2.2
  obtain ⟨_,d',hd',hgauss⟩ := h.1.gaussian_density_of_slicewise_proper_flow
    F hF hImm hProper hFlow y hD
    (fun z q hq ↦ (hArea _ isOpen_ball.measurableSet).trans_le (hSix z q hq)) hT
  have hd : HasGaussianBlowupDensity _ y T ν d := h.2.2.2.2.2.2.2.2.2.1
  exact (tendsto_nhds_unique hd.1 hgauss.1).trans_le hd'.2

end LeanGeometry.Ilmanen1995
