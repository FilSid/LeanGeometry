module

public import LeanGeometry.Ilmanen1995.FixedGaussianTestWindow
public import LeanGeometry.Ilmanen1995.LowDefectTimeSelection
public import LeanGeometry.Ilmanen1995.NormalizedOscillationLimit
public import LeanGeometry.Ilmanen1995.NormalizedPhysicalGaussianVariation

/-! # Vanishing test oscillations in an actual sequence of material flows -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Huisken1990 MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "Model" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1,0),(0,1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [LocallyCompactSpace M] [ChartedSpace Plane M] [IsManifold Model ∞ M]
  [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

set_option maxHeartbeats 1600000 in
/-- One fixed clock window of an actual smooth material MCF sequence has
asymptotically constant normalized signed test mass. Every physical window
used in the proof lies strictly before zero; the source need only be
defined there eventually. -/
public theorem exists_normalized_mcf_test_oscillation
    {I : ℕ → Set ℝ} (hI : ∀ j, IsOpen (I j)) {u v : ℝ} (huv : u ≤ v)
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ j, (a j).source) = univ)
    (hChart : ∀ j, ContMDiffOn Model Model ∞ (a j).symm (a j).target)
    (p : ℕ → Plane → M) (hp : ∀ j, Measurable (p j))
    (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (ha : ∀ j l, ContDiffOn ℝ 2 ((a j).symm.trans (a l)) ((a j).symm.trans (a l)).source)
    (F H N : ℕ → ℝ × M → E)
    (hFM : ∀ j, Measurable (F j)) (hHM : ∀ j, Measurable (H j)) (hNM : ∀ j, Measurable (N j))
    (μ : ℕ → Kernel ℝ M) (hμFin : ∀ j, IsSFiniteKernel (μ j))
    (hGeom : ∀ᶠ j in atTop,
      let P := Icc (normalizedFlowTime u) (normalizedFlowTime v)
      P ⊆ I j ∧
      IsProperMap (fun q : P × M ↦ (q.1, F j (q.1,q.2))) ∧
      (∀ l, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F j (z.1,p l z.2)) (I j ×ˢ (a l).target)) ∧
      (∀ l z, z ∈ I j ×ˢ (a l).target →
        LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun w : ℝ × Plane ↦ F j (w.1,p l w.2)) z (0,frame i))) ∧
      (∀ l z, z ∈ P ×ˢ (a l).target →
        fderiv ℝ (fun w : ℝ × Plane ↦ F j (w.1,p l w.2)) z (1,0) =
          chartMeanCurvatureVector (fun w ↦ F j (z.1,p l w)) frame z.2) ∧
      ContinuousOn (H j) (I j ×ˢ univ) ∧ ContinuousOn (N j) (I j ×ˢ univ) ∧
      (∀ l s, s ∈ P → ∀ z ∈ (a l).target,
        H j (s,p l z) = chartMeanCurvatureVector (fun w ↦ F j (s,p l w)) frame z ∧
        N j (s,p l z) = chartNormalPosition (fun w ↦ F j (s,p l w)) frame 0 z) ∧
      (∀ s ∈ I j, ∀ l, (μ j s).restrict (a l).source =
        (volume.withDensity (coareaAreaDensity (fun z ↦ F j (s,p l z)) (a l).target)).map (p l)))
    {D : ℝ} (hD : 0 ≤ D)
    (hArea : ∀ᶠ j in atTop, ∀ s ∈ Icc (normalizedFlowTime u) (normalizedFlowTime v),
      ∀ x : E, ∀ r > 0, ((μ j s).map (fun z ↦ F j (s,z))) (Metric.ball x r) ≤
        ENNReal.ofReal (D*r^2))
    (hDefect : ∀ R > 0, Tendsto (fun j ↦
      ∫⁻ t in Ioc (normalizedFlowTime u) (normalizedFlowTime v),
        ∫⁻ x in {x | F j (t,x) ∈ Metric.ball 0 R},
          ENNReal.ofReal (‖H j (t,x) + (2*(-t))⁻¹ • N j (t,x)‖^2) ∂(μ j t)) atTop (𝓝 0))
    (f : E → ℝ) (hf : ContDiff ℝ 1 f) (hfS : HasCompactSupport f) :
    let m (j : ℕ) (t : ℝ) : Measure E := (μ j t).map (fun x ↦ F j (t,x))
    ∃ (A B C : ℝ) (energy : ℕ → ℝ≥0∞), Tendsto energy atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∀ s ∈ Icc u v, ∀ t ∈ Icc u v,
        |(∫ x, f x ∂(normalizedNegativeArea (m j) (normalizedFlowTime s))) -
          (∫ x, f x ∂(normalizedNegativeArea (m j) (normalizedFlowTime t)))| ≤
          A * Real.sqrt (C * (energy j).toReal) + B * (energy j).toReal := by
  intro m
  let X (j : ℕ) := normalizedFlowPosition (F j)
  let Z (j : ℕ) := normalizedFlowResidual (H j) (N j)
  let δ (j : ℕ) (q : ℝ × M) := ‖H j q + (2 * (-q.1))⁻¹ • N j q‖^2
  let κ (j : ℕ) := @normalizedFlowKernel _ _ (μ j) (hμFin j)
  have hXM (j : ℕ) : Measurable (X j) := by
    unfold X normalizedFlowPosition normalizedFlowFactor normalizedFlowTime
    fun_prop (disch := exact hFM j)
  have hZM (j : ℕ) : Measurable (Z j) := by
    unfold Z normalizedFlowResidual normalizedFlowFactor normalizedFlowTime
    fun_prop (disch := first | exact hHM j | exact hNM j)
  obtain ⟨ψ,A,B,R,_,_,hR,hψ,hψS,hOne,hOsc⟩ :=
    exists_fixedGaussian_test_uniform_oscillation (M := M) f hf hfS
  let C : ℝ≥0 := ⟨D*R^2,mul_nonneg hD (sq_nonneg R)⟩
  let energy (j : ℕ) := ∫⁻ t in Ioc u v, ∫⁻ x in {x | X j (t,x) ∈ Metric.ball 0 R},
    ENNReal.ofReal (‖Z j (t,x)‖^2) ∂(κ j t)
  have hν : Tendsto energy atTop (𝓝 0) := by
    let R' := Real.sqrt (-normalizedFlowTime u)*R
    have hR' : 0 < R' := mul_pos (Real.sqrt_pos.mpr (neg_pos.mpr (normalizedFlowTime_lt_zero u))) hR
    let L := ENNReal.ofReal ((-normalizedFlowTime v)⁻¹)
    have hG := hDefect R' hR'
    have hB := ENNReal.Tendsto.mul (tendsto_const_nhds (x := L)) (Or.inr ENNReal.zero_ne_top)
      hG (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hB
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB (fun _ ↦ zero_le) ?_
    intro j
    let : IsSFiniteKernel (μ j) := hμFin j
    simpa only [energy,X,Z,κ,norm_sq_normalizedFlowResidual_eq_normalizedFlowDefectSq,δ,R',L] using
      normalizedFlowDefect_lintegral_le_physical (μ j) (F j) (δ j) u v hR.le
  refine ⟨A,B,(C : ℝ)*(v-u),energy,hν,?_⟩
  filter_upwards [hGeom,hArea,hν.eventually (eventually_lt_nhds (show (0 : ℝ≥0∞) < ⊤ from ENNReal.zero_lt_top))]
    with j hj hjArea hjE
  let : IsSFiniteKernel (μ j) := hμFin j
  obtain ⟨hWin,hTrack,hF,hFrame,hFlow,hH,hN,hHN,hmu⟩ := hj
  obtain ⟨hCont,_,_,_,hDerivative⟩ :=
    time_regular_normalizedFlow_fixedGaussian_gramArea_of_mcf (hI j) huv hWin a hCover hChart
      p hp hInv ha (F j) (H j) (N j) hTrack hF hFrame hFlow
      hH (fun l s hs z hz ↦ (hHN l s hs z hz).1)
      hN (fun l s hs z hz ↦ (hHN l s hs z hz).2) (μ j) hmu hψ hψS
  have htwin (s : ℝ) (hs : s ∈ Icc u v) :
      normalizedFlowTime s ∈ Icc (normalizedFlowTime u) (normalizedFlowTime v) :=
    ⟨normalizedFlowTime_strictMono.monotone hs.1,normalizedFlowTime_strictMono.monotone hs.2⟩
  have hArea' (s : ℝ) (hs : s ∈ Icc u v) : κ j s {x | X j (s,x) ∈ Metric.ball 0 R} ≤ C := by
    have hm : Measurable (fun x ↦ X j (s,x)) :=
      (hXM j).comp (measurable_const.prodMk measurable_id)
    change κ j s ((fun x ↦ X j (s,x)) ⁻¹' Metric.ball (0 : E) R) ≤ C
    rw [← Measure.map_apply hm Metric.isOpen_ball.measurableSet, show
      Measure.map (fun x ↦ X j (s,x)) (κ j s) =
        normalizedNegativeArea (m j) (normalizedFlowTime s) from map_normalizedFlowKernel _ _ (hFM j) _]
    rw [← ENNReal.ofReal_coe_nnreal]
    exact normalizedNegativeArea_ball_le_of_quadratic_bound _ (normalizedFlowTime_lt_zero s)
      (hjArea _ (htwin s hs)) 0 hR
  have hWeight (x : E) : backwardGaussian 2 0 x (-1) * ψ x = f x := hOne x
  have hBound := hOsc (κ j) (X j) (Z j) (hXM j) (hZM j) u v huv C hArea'
    (by simpa only [X,κ,hWeight] using hCont) (fun t ht ↦ by
      simpa only [X,Z,κ,δ,fixedSurfaceGaussian,hWeight,
        norm_sq_normalizedFlowResidual_eq_normalizedFlowDefectSq] using hDerivative t ht) hjE
  intro s hs t ht
  rw [integral_normalizedNegativeArea_eq_normalized_material (μ j) (F j) (hFM j) f hf.continuous.measurable,
    integral_normalizedNegativeArea_eq_normalized_material (μ j) (F j) (hFM j) f hf.continuous.measurable]
  exact hBound s hs t ht

set_option maxHeartbeats 1600000 in
/-- A weak area limit of a smooth material MCF sequence is self-similar.
Normalized area convergence holds on any moving slice in the fixed window
from -2 to -1; the selected times can therefore obey additional constraints. -/
public theorem negative_area_dilation_and_normalized_moving_area_of_mcf_sequence
    {I : ℕ → Set ℝ} (hI : ∀ j, IsOpen (I j))
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ j, (a j).source) = univ)
    (hChart : ∀ j, ContMDiffOn Model Model ∞ (a j).symm (a j).target)
    (p : ℕ → Plane → M) (hp : ∀ j, Measurable (p j))
    (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (ha : ∀ j l, ContDiffOn ℝ 2 ((a j).symm.trans (a l)) ((a j).symm.trans (a l)).source)
    (F H N : ℕ → ℝ × M → E)
    (hFM : ∀ j, Measurable (F j)) (hHM : ∀ j, Measurable (H j)) (hNM : ∀ j, Measurable (N j))
    (μ : ℕ → Kernel ℝ M) (hμFin : ∀ j, IsSFiniteKernel (μ j))
    (hGeom : ∀ u v : ℝ, u ≤ v → ∀ᶠ j in atTop,
      let P := Icc (normalizedFlowTime u) (normalizedFlowTime v)
      P ⊆ I j ∧
      IsProperMap (fun q : P × M ↦ (q.1, F j (q.1,q.2))) ∧
      (∀ l, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F j (z.1,p l z.2)) (I j ×ˢ (a l).target)) ∧
      (∀ l z, z ∈ I j ×ˢ (a l).target →
        LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun w : ℝ × Plane ↦ F j (w.1,p l w.2)) z (0,frame i))) ∧
      (∀ l z, z ∈ P ×ˢ (a l).target →
        fderiv ℝ (fun w : ℝ × Plane ↦ F j (w.1,p l w.2)) z (1,0) =
          chartMeanCurvatureVector (fun w ↦ F j (z.1,p l w)) frame z.2) ∧
      ContinuousOn (H j) (I j ×ˢ univ) ∧ ContinuousOn (N j) (I j ×ˢ univ) ∧
      (∀ l s, s ∈ P → ∀ z ∈ (a l).target,
        H j (s,p l z) = chartMeanCurvatureVector (fun w ↦ F j (s,p l w)) frame z ∧
        N j (s,p l z) = chartNormalPosition (fun w ↦ F j (s,p l w)) frame 0 z) ∧
      (∀ s ∈ I j, ∀ l, (μ j s).restrict (a l).source =
        (volume.withDensity (coareaAreaDensity (fun z ↦ F j (s,p l z)) (a l).target)).map (p l)))
    {D : ℝ} (hD : 0 ≤ D)
    (hArea : ∀ u v : ℝ, u ≤ v → ∀ᶠ j in atTop, ∀ s ∈ Icc (normalizedFlowTime u) (normalizedFlowTime v),
      ∀ x : E, ∀ r > 0, ((μ j s).map (fun z ↦ F j (s,z))) (Metric.ball x r) ≤
        ENNReal.ofReal (D*r^2))
    (hDefect : ∀ u v : ℝ, u ≤ v → ∀ R > 0, Tendsto (fun j ↦
      ∫⁻ t in Ioc (normalizedFlowTime u) (normalizedFlowTime v),
        ∫⁻ x in {x | F j (t,x) ∈ Metric.ball 0 R},
          ENNReal.ofReal (‖H j (t,x) + (2*(-t))⁻¹ • N j (t,x)‖^2) ∂(μ j t)) atTop (𝓝 0))
    (ν : ℝ → Measure E) (hReg : ∀ t < 0, (ν t).Regular)
    (hVague : ∀ t < 0,
      VagueMeasureTendsto (fun j ↦ (μ j t).map (fun x ↦ F j (t,x))) atTop (ν t))
    (hLimit : ∀ r > 0, ν (-1) (Metric.ball 0 r) ≤ ENNReal.ofReal (D*r^2)) :
    (∀ t < 0, ν t = dilateAreaMeasure (Real.sqrt (-t)) (ν (-1))) ∧
      ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ (t : ℕ → ℝ),
        (∀ᶠ j in atTop, t j ∈ Icc (-2 : ℝ) (-1)) →
        VagueMeasureTendsto (fun j ↦ normalizedNegativeArea
          (fun s ↦ (μ (φ j) s).map (fun x ↦ F (φ j) (s,x))) (t j)) atTop (ν (-1)) := by
  let m (j : ℕ) (t : ℝ) : Measure E := (μ j t).map (fun x ↦ F j (t,x))
  have hOsc (u v : ℝ) (huv : u ≤ v) (f : E → ℝ) (hf : ContDiff ℝ 1 f)
      (hfS : HasCompactSupport f) :
      ∃ (A C B : ℝ) (energy : ℕ → ℝ≥0∞), Tendsto energy atTop (𝓝 0) ∧
        ∀ᶠ j in atTop, ∀ s ∈ Icc u v, ∀ t ∈ Icc u v,
        |(∫ x, f x ∂(normalizedNegativeArea (m j) (normalizedFlowTime s))) -
          (∫ x, f x ∂(normalizedNegativeArea (m j) (normalizedFlowTime t)))| ≤
          A * Real.sqrt (C * (energy j).toReal) + B * (energy j).toReal := by
    obtain ⟨A,B,C,energy,he,he'⟩ := exists_normalized_mcf_test_oscillation hI huv a hCover
      hChart p hp hInv ha F H N hFM hHM hNM μ hμFin (hGeom u v huv) hD
      (hArea u v huv) (hDefect u v huv) f hf hfS
    exact ⟨A,C,B,energy,he,he'⟩
  have hMass (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (t : ℕ → ℝ)
      (u v : ℝ) (huv : u ≤ v)
      (hTimes : ∀ᶠ j in atTop, t j < 0 ∧ normalizedFlowClock (t j) ∈ Icc u v) :
      ∀ K : Set E, IsCompact K → ∃ C : ℝ≥0,
        (∀ᶠ j in atTop, normalizedNegativeArea (m (φ j)) (t j) K ≤ C) ∧ ν (-1) K ≤ C := by
    intro K hK
    obtain ⟨R,hR⟩ := hK.isBounded.subset_ball (0 : E)
    let r := max 1 R
    have hr : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
    have hIn : K ⊆ Metric.ball 0 r := hR.trans (Metric.ball_subset_ball (le_max_right _ _))
    let C : ℝ≥0 := ⟨D*r^2,mul_nonneg hD (sq_nonneg r)⟩
    have hC : (C : ℝ≥0∞) = ENNReal.ofReal (D*r^2) := by
      rw [← ENNReal.ofReal_coe_nnreal]; rfl
    refine ⟨C,?_,(measure_mono hIn).trans (hC.symm ▸ hLimit r hr)⟩
    filter_upwards [hφ.eventually (hArea u v huv),hTimes] with j hj ht
    have ht' : t j ∈ Icc (normalizedFlowTime u) (normalizedFlowTime v) := by
      rw [← normalizedFlowTime_clock ht.1]
      exact ⟨normalizedFlowTime_strictMono.monotone ht.2.1,
        normalizedFlowTime_strictMono.monotone ht.2.2⟩
    rw [hC]
    exact (measure_mono hIn).trans
      (normalizedNegativeArea_ball_le_of_quadratic_bound (m (φ j)) ht.1 (hj _ ht') 0 hr)
  have hMove (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (t : ℕ → ℝ)
      (u v : ℝ) (hZero : (0 : ℝ) ∈ Icc u v)
      (hTimes : ∀ᶠ j in atTop, t j < 0 ∧ normalizedFlowClock (t j) ∈ Icc u v) :
      VagueMeasureTendsto (fun j ↦ normalizedNegativeArea (m (φ j)) (t j)) atTop (ν (-1)) := by
    refine vagueMeasureTendsto_normalizedNegativeArea_moving_of_energy_oscillation
      (fun j ↦ m (φ j)) t u v hZero hTimes
      ((hVague _ (by norm_num : (-1:ℝ)<0)).comp hφ)
      (hMass φ hφ t u v (hZero.1.trans hZero.2) hTimes) ?_
    intro f hf hfS
    obtain ⟨A,C,B,e,he,he'⟩ := hOsc u v (hZero.1.trans hZero.2) f hf hfS
    exact ⟨A,C,B,e ∘ φ,he.comp hφ,hφ.eventually he'⟩
  constructor
  · apply eq_dilateAreaMeasure_of_normalizedNegativeArea_limit m ν hReg hVague
    intro t ht
    let u := min 0 (normalizedFlowClock t)
    let v := max 0 (normalizedFlowClock t)
    exact hMove id tendsto_id (fun _ ↦ t) u v
      ⟨min_le_left _ _,le_max_left _ _⟩ (.of_forall fun _ ↦ ⟨ht,min_le_right _ _,le_max_right _ _⟩)
  · intro φ hφ t ht
    let u := normalizedFlowClock (-2)
    have hu : u ≤ 0 := normalizedFlowTime_strictMono.le_iff_le.mp (by
      rw [show normalizedFlowTime u = -2 from normalizedFlowTime_clock (by norm_num),
        normalizedFlowTime_zero]; norm_num)
    refine hMove φ hφ t u 0 ⟨hu,le_rfl⟩ ?_
    filter_upwards [ht] with j hj
    have htj : t j < 0 := hj.2.trans_lt (by norm_num)
    refine ⟨htj,normalizedFlowTime_strictMono.le_iff_le.mp ?_,
      normalizedFlowTime_strictMono.le_iff_le.mp ?_⟩
    · rw [show normalizedFlowTime u = -2 from normalizedFlowTime_clock (by norm_num),
        normalizedFlowTime_clock htj]
      exact hj.1
    · rw [normalizedFlowTime_clock htj, normalizedFlowTime_zero]
      exact hj.2

set_option maxHeartbeats 1600000 in
/-- A weak area limit of a smooth material MCF sequence with vanishing
local physical defect is self-similar at all negative times. A further
subsequence has genuine low-defect times approaching -1 from the left,
and the normalized areas of those same slices tend to the canonical
weight. This theorem concerns area; the limit has not been identified
with an integral varifold. -/
public theorem negative_area_dilation_and_lowDefect_slices_of_mcf_sequence
    {I : ℕ → Set ℝ} (hI : ∀ j, IsOpen (I j))
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ j, (a j).source) = univ)
    (hChart : ∀ j, ContMDiffOn Model Model ∞ (a j).symm (a j).target)
    (p : ℕ → Plane → M) (hp : ∀ j, Measurable (p j))
    (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (ha : ∀ j l, ContDiffOn ℝ 2 ((a j).symm.trans (a l)) ((a j).symm.trans (a l)).source)
    (F H N : ℕ → ℝ × M → E)
    (hFM : ∀ j, Measurable (F j)) (hHM : ∀ j, Measurable (H j)) (hNM : ∀ j, Measurable (N j))
    (μ : ℕ → Kernel ℝ M) (hμFin : ∀ j, IsSFiniteKernel (μ j))
    (hGeom : ∀ u v : ℝ, u ≤ v → ∀ᶠ j in atTop,
      let P := Icc (normalizedFlowTime u) (normalizedFlowTime v)
      P ⊆ I j ∧
      IsProperMap (fun q : P × M ↦ (q.1, F j (q.1,q.2))) ∧
      (∀ l, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F j (z.1,p l z.2)) (I j ×ˢ (a l).target)) ∧
      (∀ l z, z ∈ I j ×ˢ (a l).target →
        LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun w : ℝ × Plane ↦ F j (w.1,p l w.2)) z (0,frame i))) ∧
      (∀ l z, z ∈ P ×ˢ (a l).target →
        fderiv ℝ (fun w : ℝ × Plane ↦ F j (w.1,p l w.2)) z (1,0) =
          chartMeanCurvatureVector (fun w ↦ F j (z.1,p l w)) frame z.2) ∧
      ContinuousOn (H j) (I j ×ˢ univ) ∧ ContinuousOn (N j) (I j ×ˢ univ) ∧
      (∀ l s, s ∈ P → ∀ z ∈ (a l).target,
        H j (s,p l z) = chartMeanCurvatureVector (fun w ↦ F j (s,p l w)) frame z ∧
        N j (s,p l z) = chartNormalPosition (fun w ↦ F j (s,p l w)) frame 0 z) ∧
      (∀ s ∈ I j, ∀ l, (μ j s).restrict (a l).source =
        (volume.withDensity (coareaAreaDensity (fun z ↦ F j (s,p l z)) (a l).target)).map (p l)))
    {D : ℝ} (hD : 0 ≤ D)
    (hArea : ∀ u v : ℝ, u ≤ v → ∀ᶠ j in atTop, ∀ s ∈ Icc (normalizedFlowTime u) (normalizedFlowTime v),
      ∀ x : E, ∀ r > 0, ((μ j s).map (fun z ↦ F j (s,z))) (Metric.ball x r) ≤
        ENNReal.ofReal (D*r^2))
    (hDefect : ∀ u v : ℝ, u ≤ v → ∀ R > 0, Tendsto (fun j ↦
      ∫⁻ t in Ioc (normalizedFlowTime u) (normalizedFlowTime v),
        ∫⁻ x in {x | F j (t,x) ∈ Metric.ball 0 R},
          ENNReal.ofReal (‖H j (t,x) + (2*(-t))⁻¹ • N j (t,x)‖^2) ∂(μ j t)) atTop (𝓝 0))
    (ν : ℝ → Measure E) (hReg : ∀ t < 0, (ν t).Regular)
    (hVague : ∀ t < 0,
      VagueMeasureTendsto (fun j ↦ (μ j t).map (fun x ↦ F j (t,x))) atTop (ν t))
    (hLimit : ∀ r > 0, ν (-1) (Metric.ball 0 r) ≤ ENNReal.ofReal (D*r^2)) :
    (∀ t < 0, ν t = dilateAreaMeasure (Real.sqrt (-t)) (ν (-1))) ∧
      ∃ (φ : ℕ → ℕ) (t : ℕ → ℝ), StrictMono φ ∧
        (∀ j : ℕ, t j ∈ Ioc (-1 - 1/((j : ℝ)+1)) (-1)) ∧ Tendsto t atTop (𝓝 (-1)) ∧
        (∀ R : ℝ, Tendsto (fun j ↦ ∫⁻ x in {x | F (φ j) (t j,x) ∈ Metric.ball 0 R},
          ENNReal.ofReal (‖H (φ j) (t j,x) + (2*(-t j))⁻¹ • N (φ j) (t j,x)‖^2)
            ∂(μ (φ j) (t j))) atTop (𝓝 0)) ∧
        VagueMeasureTendsto (fun j ↦ normalizedNegativeArea
          (fun s ↦ (μ (φ j) s).map (fun x ↦ F (φ j) (s,x))) (t j)) atTop (ν (-1)) := by
  obtain ⟨hDilation,hMoving⟩ := negative_area_dilation_and_normalized_moving_area_of_mcf_sequence
    hI a hCover hChart p hp hInv ha F H N hFM hHM hNM μ hμFin hGeom hD hArea hDefect ν hReg hVague hLimit
  refine ⟨hDilation,?_⟩
  let Dens (j : ℕ) (s R : ℝ) := ∫⁻ x in {x | F j (s,x) ∈ Metric.ball 0 R},
      ENNReal.ofReal (‖H j (s,x) + (2*(-s))⁻¹ • N j (s,x)‖^2) ∂(μ j s)
  have hDens j s : Monotone (Dens j s) := by
    intro r R hr
    have hSub : {x | F j (s,x) ∈ Metric.ball 0 r} ⊆ {x | F j (s,x) ∈ Metric.ball 0 R} :=
      preimage_mono (Metric.ball_subset_ball hr)
    exact lintegral_mono' (Measure.restrict_mono hSub le_rfl) le_rfl
  have hEnergy (s : ℝ) (hs : s < (-1:ℝ)) (R : ℝ) (hR : 0 < R) :
      Tendsto (fun j ↦ ∫⁻ t in Ioc s (-1), Dens j t R) atTop (𝓝 0) := by
    have hc : normalizedFlowClock s ≤ 0 := normalizedFlowTime_strictMono.le_iff_le.mp (by
      rw [normalizedFlowTime_clock (hs.trans (by norm_num)),normalizedFlowTime_zero]; exact hs.le)
    simpa only [normalizedFlowTime_clock (hs.trans (by norm_num)),normalizedFlowTime_zero,Dens]
      using hDefect (normalizedFlowClock s) 0 hc R hR
  obtain ⟨φ,t,hφ,ht,htL,he⟩ := exists_lowDefectTime_subsequence Dens hDens hEnergy
  refine ⟨φ,t,hφ,ht,htL,he,?_⟩
  refine hMoving φ hφ.tendsto_atTop t (.of_forall fun j ↦ ?_)
  have he' : 1/((j:ℝ)+1) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    simp
  exact ⟨by linarith [(ht j).1],(ht j).2⟩

end LeanGeometry.Ilmanen1995
