module

public import LeanGeometry.Ilmanen1995.SlicewiseGaussianDensity
public import LeanGeometry.Ilmanen1995.SlicewiseMovingArea
import LeanGeometry.Ilmanen1995.GaussianPoleContinuity
import LeanGeometry.Ilmanen1995.VagueCurvatureBudget
import LeanGeometry.Ilmanen1995.NormalizedOscillationLimit
import all LeanGeometry.Ilmanen1995.MovingWindowOscillation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Gaussian convergence and the maximal Gaussian mass of a blowup -/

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

/-- The same area ratio bound works at every center of every
unrescaled slice of the half-open flow. -/
public theorem all_center_growth_of_slicewise_proper_flow
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ z : E, ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball z q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (hT : 0 < T) :
    let C := gaussianBallGrowthConstant * D
    let m := (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x)))
    ∀ s ∈ Ico 0 T, ∀ x : E, ∀ r > 0, m s (Metric.ball x r) ≤ ENNReal.ofReal (C*r^2) := by
  intro C m s hs x r hr
  unfold m
  rw [Measure.map_apply (hProper s hs).continuous.measurable Metric.isOpen_ball.measurableSet]
  exact (area_and_meanCurvature_of_slicewise_proper_flow F hF hImm hProper hFlow x hD (hInitial x)
    (Real.sqrt_pos.mpr hT) (by rw [Real.sq_sqrt hT.le]; exact sub_nonneg.mpr le_rfl)
    le_rfl).1 s hs r hr

/-- The centered Gaussian integral of every negative-time limit equals
the terminal density. The whole family of translated Gaussians is
bounded above by that same number. -/
@[expose] public def HasGaussianBlowupDensity (m : ℝ → Measure E) (y : E) (T : ℝ)
    (ν : ℝ → Measure E) (d : ℝ) : Prop :=
  Tendsto (fun u ↦ surfaceGaussianMass (m u) y T u) (𝓝[<] T) (𝓝 d) ∧
    ∀ t < 0, surfaceGaussianMass (ν t) 0 0 t = d ∧
      ∀ (z : E) (s : ℝ), t < s →
        Integrable (fun x ↦ backwardGaussian 2 s (x-z) t) (ν t) ∧
        surfaceGaussianMass (ν t) z s t ≤ d

private theorem shifted_mass_comparison [Nonempty M]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ z : E, ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball z q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (hT : 0 < T) (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0))
    {t s : ℝ} (ht : t < 0) (hs : t < s) (z : E)
    {d d' : ℝ}
    (hd : Tendsto (fun u ↦ surfaceGaussianMass ((fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x))) u) y T u)
      (𝓝[<] T) (𝓝 d))
    (hd' : Tendsto (fun j ↦ surfaceGaussianMass
      (parabolicAreaFlowRescale y T (k j) (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x))) t) z s t)
      atTop (𝓝 d')) : d' ≤ d := by
  let m := (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x)))
  let u (j : ℕ) := T + k j^2 * t
  let q (j : ℕ) := T + k j^2 * s
  let c (j : ℕ) := y + k j • z
  have hc : Tendsto c atTop (𝓝 y) := by simpa [c] using (hz.smul_const z).const_add y
  have hq : Tendsto q atTop (𝓝 T) := by simpa [q] using ((hz.pow 2).mul_const s).const_add T
  have hu : Tendsto u atTop (𝓝[<] T) := tendsto_moving_time_left ht hp hz
    (.of_forall fun _ ↦ (show t ∈ Icc t t from ⟨le_rfl,le_rfl⟩))
  apply ge_of_tendsto hd
  filter_upwards [Ioo_mem_nhdsLT hT] with a ha
  have hb := sub_pos.mpr ha.2
  have hI := (surfaceGaussianMass_of_slicewise_proper_flow F hF hImm hProper hFlow y hD
    (hInitial y) (a+4*(T-a))).2 a ⟨ha.1.le,lt_min ha.2 (by linarith)⟩
  have hlim := tendsto_surfaceGaussianMass_pole ha.2 hI.2 hc hq
  apply le_of_tendsto_of_tendsto hd' hlim
  filter_upwards [hu.eventually (Ioo_mem_nhdsLT ha.2)] with j hj
  have hlt : u j < q j := add_lt_add_right (mul_lt_mul_of_pos_left hs (sq_pos_of_pos (hp j))) T
  change surfaceGaussianMass (parabolicAreaRescale y (k j) (m (u j))) z s t ≤ _
  rw [surfaceGaussianMass_parabolicAreaRescale _ y z T (hp j) hs]
  exact (surfaceGaussianMass_of_slicewise_proper_flow F hF hImm hProper hFlow
    (c j) hD (hInitial _) (q j)).1 ⟨ha.1.le,lt_min ha.2 (hj.1.trans hlt)⟩
    ⟨(ha.1.trans hj.1).le,lt_min hj.2 hlt⟩ hj.1.le

set_option maxHeartbeats 850000 in
/-- Lemma 8(c) for a prescribed negative-time blowup of a smooth
slicewise proper flow. The kernel on the limiting t-slice is evaluated
at t, as in the last display of p. 15. The same density bounds all
other Gaussian poles, even at later pole times. -/
public theorem IsWeakAreaBlowupAt.gaussian_density_of_slicewise_proper_flow [Nonempty M]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ z : E, ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball z q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (hT : 0 < T)
    {ν : ℝ → Measure E}
    (hWeak : IsWeakAreaBlowupAt (Ico 0 T)
      (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x))) y T ν) :
    let m := (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x)))
    let C := gaussianBallGrowthConstant * D
    (∀ t < 0, ∀ x : E, ∀ r > 0, ν t (Metric.ball x r) ≤ ENNReal.ofReal (C*r^2)) ∧
    ∃ d ∈ Icc 0 D, HasGaussianBlowupDensity m y T ν d := by
  intro m C
  obtain ⟨d,hd,hl⟩ := exists_gaussian_density_of_slicewise_proper_flow F hF hImm hProper hFlow
    y hD (hInitial y) hT
  obtain ⟨k,hp,hz,hν⟩ := hWeak
  have hC : 0 ≤ C := by dsimp [C,gaussianBallGrowthConstant]; positivity
  have hpos := div_nonneg hC Real.pi_pos.le
  have hM := all_center_growth_of_slicewise_proper_flow F hF hImm hProper hFlow hD hInitial hT
  have hA (t : ℝ) (ht : t < 0) : ∀ᶠ j in atTop, ∀ x : E, ∀ r > 0,
      parabolicAreaFlowRescale y T (k j) m t (Metric.ball x r) ≤ ENNReal.ofReal (C*r^2) := by
    filter_upwards [(hν t ht).2.2.1] with j hj
    exact fun x r hr ↦ parabolicAreaRescale_ball_le_of_quadratic_bound y x (hp j) (hM _ hj) hr
  have hB (t : ℝ) (ht : t < 0) (x : E) (r : ℝ) (hr : 0 < r) :
      ν t (Metric.ball x r) ≤ ENNReal.ofReal (C*r^2) := by
    let := (hν t ht).1
    exact (hν t ht).2.2.2.measure_open_le_of_tendsto_bound Metric.isOpen_ball tendsto_const_nhds
      ((hA t ht).mono fun _ hj ↦ hj x r hr)
  refine ⟨hB,d,hd,hl,fun t ht ↦ ?_⟩
  let := (hν t ht).1
  have hlim (z : E) (s : ℝ) (hs : t < s) := (hν t ht).2.2.2.tendsto_surfaceGaussianMass
    z hs hpos ((hA t ht).mono fun j hj r hr ↦ by
      rw [div_mul_cancel₀ _ Real.pi_ne_zero]
      exact hj z r hr)
  constructor
  · have hL := hl.comp (tendsto_moving_time_left (T := T) ht hp hz
      (.of_forall fun _ ↦ (show t ∈ Icc t t from ⟨le_rfl,le_rfl⟩)))
    refine tendsto_nhds_unique (hlim 0 0 ht) (hL.congr' (.of_forall fun j ↦ ?_))
    change _ = surfaceGaussianMass (parabolicAreaRescale y (k j) (m (T+k j^2*t))) 0 0 t
    rw [surfaceGaussianMass_parabolicAreaRescale _ y 0 T (hp j) ht,smul_zero,add_zero,
      mul_zero,add_zero]
    rfl
  · intro z s hs
    refine ⟨(integrable_surfaceGaussian_of_area_ratio _ z hs hpos ?_).1,
      shifted_mass_comparison F hF hImm hProper hFlow y hD hInitial hT k hp hz ht hs z hl
        (hlim z s hs)⟩
    intro r hr
    rw [div_mul_cancel₀ _ Real.pi_ne_zero]
    exact hB t ht z r hr

end LeanGeometry.Ilmanen1995
