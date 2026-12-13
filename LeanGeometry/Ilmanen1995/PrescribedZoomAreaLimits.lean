module

public import LeanGeometry.Ilmanen1995.MCFBlowupDissipation
public import LeanGeometry.Ilmanen1995.NormalizedMCFTestLimit
public import LeanGeometry.Ilmanen1995.PrescribedZoomFlowGeometry

/-! # Self-similar area blowup from one prescribed material flow -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Huisken1990 MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal Manifold MeasureTheory Topology

local notation "Plane" => ℝ × ℝ
local notation "mod" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold mod ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1600000 in
/-- The prescribed source flow produces self-similar area limits, local
defect decay and normalized area convergence along arbitrary moving
times in the window from -2 to -1. All use the same Gram kernel. -/
public theorem exists_selfSimilar_areaBlowup_and_movingArea_of_spacetime_proper_mcf
    [LocallyCompactSpace M] [SecondCountableTopology E]
    {I : Set ℝ} (hI : IsOpen I) {T : ℝ} (hT : 0 < T) (hWin : Ico 0 T ⊆ I)
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ j, (a j).source) = univ)
    (hChart : ∀ j, ContMDiffOn mod mod ∞ (a j).symm (a j).target)
    (ha : ∀ j l, ContDiffOn ℝ 2 ((a j).symm.trans (a l)) ((a j).symm.trans (a l)).source)
    (p : ℕ → Plane → M) (hp : ∀ j, Measurable (p j))
    (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (F : ℝ × M → E) (hFM : Measurable F)
    (hTrack : ∀ b ∈ Ico 0 T, IsProperMap (fun q : Icc (0 : ℝ) b × M ↦ (q.1, F (q.1, q.2))))
    (hF : ∀ l, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) (I ×ˢ (a l).target))
    (hFrame : ∀ l z, z ∈ I ×ˢ (a l).target →
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (0,frame i)))
    (hFlow : ∀ l z, z ∈ Ico 0 T ×ˢ (a l).target →
      fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (1,0) =
        chartMeanCurvatureVector (fun w ↦ F (z.1,p l w)) frame z.2)
    (ν₀ : Measure M) (hν₀ : ∀ l, ν₀.restrict (a l).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (0,p l z)) (a l).target)).map (p l))
    {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ x : E, ∀ q > 0,
      ν₀ {m | ‖F (0,m) - x‖ < q} ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (y : E) (scales : ℕ → ℝ) (hpos : ∀ j, 0 < scales j)
    (hzero : Tendsto scales atTop (𝓝 0)) :
    ∃ (μ : Kernel ℝ M) (H N : ℝ × M → E), IsSFiniteKernel μ ∧ μ 0 = ν₀ ∧
      (∀ s ∈ I, ∀ l, (μ s).restrict (a l).source =
        (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p l z)) (a l).target)).map (p l)) ∧
      (∀ l s z, s ∈ Ico 0 T → z ∈ (a l).target →
        H (s,p l z) = chartMeanCurvatureVector (fun w ↦ F (s,p l w)) frame z ∧
        N (s,p l z) = chartNormalPosition (fun w ↦ F (s,p l w)) frame y z) ∧
      Measurable H ∧ Measurable N ∧ ContinuousOn H (I ×ˢ univ) ∧ ContinuousOn N (I ×ˢ univ) ∧
      (∀ t ∈ Ico 0 T, ∀ x : E, ∀ r > 0, ((μ t).map (fun z ↦ F (t,z)))
        (Metric.ball x r) ≤ ENNReal.ofReal (gaussianBallGrowthConstant * D * r ^ 2)) ∧
      (let m (t : ℝ) : Measure E := (μ t).map (fun x ↦ F (t,x))
       let δ (z : ℝ × M) := ‖H z + (2 * (T - z.1))⁻¹ • N z‖ ^ 2
       (∀ u v : ℝ, u ≤ v → v < 0 → ∀ R : ℝ,
         Tendsto (fun j ↦ parabolicDefectBallEnergy y T (scales j) F
           (fun t ↦ μ t) δ u v R) atTop (𝓝 0)) ∧
       ∃ (ν : ℝ → Measure E) (φ : ℕ → ℕ), StrictMono φ ∧ IsWeakAreaBlowupAt (Ico 0 T) m y T ν ∧
        (∀ t < 0, VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (scales (φ j)) m t)
          atTop (ν t) ∧
          (∀ x : E, ∀ r > 0, ν t (Metric.ball x r) ≤
            ENNReal.ofReal (gaussianBallGrowthConstant * D * r ^ 2)) ∧
          ν t = dilateAreaMeasure (Real.sqrt (-t)) (ν (-1))) ∧
        ∀ (η : ℕ → ℕ), Tendsto η atTop atTop → ∀ (τ : ℕ → ℝ),
          (∀ᶠ j in atTop, τ j ∈ Icc (-2 : ℝ) (-1)) →
          VagueMeasureTendsto (fun j ↦ normalizedNegativeArea
            (parabolicAreaFlowRescale y T (scales (φ (η j))) m) (τ j)) atTop (ν (-1))) := by
  obtain ⟨μ,H,N,hμFin,hμ₀,hμ,hHN,hHM,hNM,hHC,hNC,hArea,hBlowup,hDefect⟩ :=
    exists_prescribed_zoom_blowup_data_of_spacetime_proper_mcf
      hI hT hWin a hCover hChart ha p hp hInv F hFM hTrack hF hFrame hFlow
      ν₀ hν₀ hD hInitial y scales hpos hzero
  let : IsSFiniteKernel μ := hμFin
  have hFields (l : ℕ) (s : ℝ) (z : Plane) (hs : s ∈ Ico 0 T) (hz : z ∈ (a l).target) :
      H (s,p l z) = chartMeanCurvatureVector (fun w ↦ F (s,p l w)) frame z ∧
      N (s,p l z) = chartNormalPosition (fun w ↦ F (s,p l w)) frame y z :=
    hHN l s z hs hz
  obtain ⟨ν,φ,hφ,hWeak,hSeq⟩ := hBlowup
  let m (t : ℝ) : Measure E := (μ t).map (fun x ↦ F (t,x))
  let k (j : ℕ) := scales (φ j)
  have hφL : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hk (j : ℕ) : 0 < k j := hpos (φ j)
  have hkL : Tendsto k atTop (𝓝 0) := hzero.comp hφL
  let P (j : ℕ) := parabolicPreterminalTimeSet T (k j)
  let G (j : ℕ) := parabolicMaterialPosition y T (k j) F
  let A (j : ℕ) := parabolicMaterialMeanCurvature T (k j) H
  let B (j : ℕ) := parabolicMaterialNormalPosition T (k j) N
  let κ (j : ℕ) := parabolicMaterialKernel T (k j) μ
  let δ (z : ℝ × M) := ‖H z + (2 * (T - z.1))⁻¹ • N z‖ ^ 2
  let C := gaussianBallGrowthConstant * D
  have hC : 0 ≤ C := by dsimp [C,gaussianBallGrowthConstant]; positivity
  have hP (j : ℕ) : IsOpen (P j) := isOpen_Ioo.preimage (by fun_prop)
  have hKM (j : ℕ) : IsSFiniteKernel (κ j) := by dsimp [κ]; infer_instance
  have hReindex (j : ℕ) : Measurable (fun z : ℝ × M ↦ (T + k j ^ 2*z.1,z.2)) := by fun_prop
  have hGM (j : ℕ) : Measurable (G j) :=
    ((hFM.comp (hReindex j)).sub_const y).const_smul _
  have hAM (j : ℕ) : Measurable (A j) := (hHM.comp (hReindex j)).const_smul _
  have hBM (j : ℕ) : Measurable (B j) := (hNM.comp (hReindex j)).const_smul _
  have hMap (j : ℕ) (t : ℝ) :
      (κ j t).map (fun x ↦ G j (t,x)) = parabolicAreaFlowRescale y T (k j) m t := by
    change (parabolicMaterialKernel T (k j) μ t).map _ = _
    rw [parabolicMaterialKernel_apply]
    exact map_parabolicMaterialPosition y T (k j) t F hFM (fun t ↦ μ t)
  have hWinZoom {u v : ℝ} (hv : v < 0) : ∀ᶠ j in atTop, Icc u v ⊆ P j := by
    exact eventually_parabolicPreterminalTimeSet_contains_Icc hT hv k hk hkL
  have hAreaZoom (u v : ℝ) (_ : u ≤ v) :
      ∀ᶠ j in atTop, ∀ t ∈ Icc (normalizedFlowTime u) (normalizedFlowTime v),
        ∀ x : E, ∀ r > 0, (κ j t).map (fun z ↦ G j (t,z)) (Metric.ball x r) ≤
          ENNReal.ofReal (C*r^2) := by
    filter_upwards [hWinZoom (u := normalizedFlowTime u) (normalizedFlowTime_lt_zero v)] with j hj
    intro t ht x r hr
    have hs : T + k j ^ 2*t ∈ Ioo 0 T := hj ht
    rw [hMap]
    exact parabolicAreaRescale_ball_le_of_quadratic_bound y x (hk j) (hArea _ ⟨hs.1.le,hs.2⟩) hr
  have hSlice (j : ℕ) (t R : ℝ) :
      (∫⁻ x in {x | G j (t,x) ∈ Metric.ball 0 R}, ENNReal.ofReal
        (‖A j (t,x) + (2 * (-t))⁻¹ • B j (t,x)‖ ^ 2) ∂(κ j t)) =
      ∫⁻ x in {x | G j (t,x) ∈ Metric.ball 0 R},
        ENNReal.ofReal (parabolicMaterialSquaredDefect T (k j) δ (t,x))
          ∂(parabolicMaterialMeasure T (k j) (fun t ↦ μ t) t) := by
    have hReal (x : M) :
        ‖A j (t,x) + (2 * (-t))⁻¹ • B j (t,x)‖ ^ 2 =
          parabolicMaterialSquaredDefect T (k j) δ (t,x) := by
      exact parabolicMaterial_residual_sq_eq_defect T (hk j) H N (t,x)
    simp_rw [hReal]
    change (∫⁻ x in _, _ ∂(parabolicMaterialKernel T (k j) μ t)) = _
    rw [parabolicMaterialKernel_apply]
  have hDE (u v : ℝ) (huv : u ≤ v) (R : ℝ) (_ : 0 < R) :
      Tendsto (fun j ↦ ∫⁻ t in Ioc (normalizedFlowTime u) (normalizedFlowTime v),
        ∫⁻ x in {x | G j (t,x) ∈ Metric.ball 0 R},
          ENNReal.ofReal (‖A j (t,x) + (2*(-t))⁻¹ • B j (t,x)‖ ^ 2) ∂(κ j t)) atTop (𝓝 0) := by
    have h := (hDefect (normalizedFlowTime u) (normalizedFlowTime v)
      (normalizedFlowTime_strictMono.monotone huv) (normalizedFlowTime_lt_zero v) R).comp hφL
    refine h.congr' (.of_forall fun j ↦ ?_)
    unfold parabolicDefectBallEnergy
    exact setLIntegral_congr_fun measurableSet_Ioc (fun t _ ↦ (hSlice j t R).symm)
  have hReg (t : ℝ) (ht : t < 0) : (ν t).Regular := by
    obtain ⟨_,_,_,hr⟩ := hWeak
    exact (hr t ht).1
  have hVague (t : ℝ) (ht : t < 0) :
      VagueMeasureTendsto (fun j ↦ (κ j t).map (fun x ↦ G j (t,x))) atTop (ν t) := by
    simp_rw [hMap]
    exact (hSeq t ht).1
  have hLimit (r : ℝ) (hr : 0 < r) : ν (-1) (Metric.ball 0 r) ≤ ENNReal.ofReal (C*r^2) :=
    (hSeq (-1) (by norm_num)).2 0 r hr
  -- The geometric inputs are obtained from the single source on each valid window.
  have hGeom (u v : ℝ) (huv : u ≤ v) :=
    eventually_prescribedZoomFlowGeometry hT hWin a p hp y F H N
      hTrack hF hFrame hFlow hHC hNC
      hFields μ hμ k hk hkL
      (normalizedFlowTime_strictMono.monotone huv) (normalizedFlowTime_lt_zero v)
  obtain ⟨hDilation,hMoving⟩ :=
    negative_area_dilation_and_normalized_moving_area_of_mcf_sequence hP a hCover hChart
      p hp hInv ha G A B hGM hAM hBM κ hKM hGeom hC hAreaZoom hDE ν hReg hVague hLimit
  refine ⟨μ,H,N,hμFin,hμ₀,hμ,hFields,hHM,hNM,hHC,hNC,hArea,hDefect,ν,φ,hφ,hWeak,
    (fun t ht ↦ ⟨(hSeq t ht).1,(hSeq t ht).2,hDilation t ht⟩),?_⟩
  simp_rw [hMap] at hMoving
  exact hMoving

set_option maxHeartbeats 1600000 in
/-- For a single preterminal spacetime-proper smooth immersed MCF and an
arbitrary prescribed zoom sequence, the negative-time weak area limit is
a two-dimensional dilation of its slice at -1. The same material kernel
gives a further sequence of actual low-defect slices whose normalized
ambient area tends to the canonical weight. Only the physical windows
that are eventually inside the source flow are used. -/
public theorem exists_selfSimilar_areaBlowup_and_lowDefect_slices_of_spacetime_proper_mcf
    [LocallyCompactSpace M] [SecondCountableTopology E]
    {I : Set ℝ} (hI : IsOpen I) {T : ℝ} (hT : 0 < T) (hWin : Ico 0 T ⊆ I)
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ j, (a j).source) = univ)
    (hChart : ∀ j, ContMDiffOn mod mod ∞ (a j).symm (a j).target)
    (ha : ∀ j l, ContDiffOn ℝ 2 ((a j).symm.trans (a l)) ((a j).symm.trans (a l)).source)
    (p : ℕ → Plane → M) (hp : ∀ j, Measurable (p j))
    (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (F : ℝ × M → E) (hFM : Measurable F)
    (hTrack : ∀ b ∈ Ico 0 T, IsProperMap (fun q : Icc (0 : ℝ) b × M ↦ (q.1, F (q.1, q.2))))
    (hF : ∀ l, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) (I ×ˢ (a l).target))
    (hFrame : ∀ l z, z ∈ I ×ˢ (a l).target →
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (0,frame i)))
    (hFlow : ∀ l z, z ∈ Ico 0 T ×ˢ (a l).target →
      fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (1,0) =
        chartMeanCurvatureVector (fun w ↦ F (z.1,p l w)) frame z.2)
    (ν₀ : Measure M) (hν₀ : ∀ l, ν₀.restrict (a l).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (0,p l z)) (a l).target)).map (p l))
    {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ x : E, ∀ q > 0,
      ν₀ {m | ‖F (0,m) - x‖ < q} ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (y : E) (scales : ℕ → ℝ) (hpos : ∀ j, 0 < scales j)
    (hzero : Tendsto scales atTop (𝓝 0)) :
    ∃ (μ : Kernel ℝ M) (H N : ℝ × M → E), IsSFiniteKernel μ ∧ μ 0 = ν₀ ∧
      (∀ s ∈ I, ∀ l, (μ s).restrict (a l).source =
        (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p l z)) (a l).target)).map (p l)) ∧
      (∀ l s z, s ∈ Ico 0 T → z ∈ (a l).target →
        H (s,p l z) = chartMeanCurvatureVector (fun w ↦ F (s,p l w)) frame z ∧
        N (s,p l z) = chartNormalPosition (fun w ↦ F (s,p l w)) frame y z) ∧
      Measurable H ∧ Measurable N ∧ ContinuousOn H (I ×ˢ univ) ∧ ContinuousOn N (I ×ˢ univ) ∧
      (let m (t : ℝ) : Measure E := (μ t).map (fun x ↦ F (t,x))
       let δ (z : ℝ × M) := ‖H z + (2 * (T - z.1))⁻¹ • N z‖ ^ 2
       ∃ (ν : ℝ → Measure E) (φ : ℕ → ℕ), StrictMono φ ∧ IsWeakAreaBlowupAt (Ico 0 T) m y T ν ∧
        (∀ t < 0, VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (scales (φ j)) m t)
          atTop (ν t) ∧
          (∀ x : E, ∀ r > 0, ν t (Metric.ball x r) ≤
            ENNReal.ofReal (gaussianBallGrowthConstant * D * r ^ 2)) ∧
          ν t = dilateAreaMeasure (Real.sqrt (-t)) (ν (-1))) ∧
        ∃ (η : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono η ∧
          (∀ j : ℕ, τ j ∈ Ioc (-1 - 1/((j : ℝ)+1)) (-1)) ∧
          Tendsto τ atTop (𝓝 (-1)) ∧
          (∀ᶠ j in atTop, T + (scales (φ (η j)))^2 * τ j ∈ Ioo 0 T) ∧
          (∀ R : ℝ, Tendsto (fun j ↦
            ∫⁻ x in {x | parabolicMaterialPosition y T (scales (φ (η j))) F (τ j,x) ∈ Metric.ball 0 R},
              ENNReal.ofReal (parabolicMaterialSquaredDefect T (scales (φ (η j))) δ (τ j,x))
                ∂(parabolicMaterialMeasure T (scales (φ (η j))) (fun t ↦ μ t) (τ j))) atTop (𝓝 0)) ∧
          VagueMeasureTendsto (fun j ↦ normalizedNegativeArea
            (parabolicAreaFlowRescale y T (scales (φ (η j))) m) (τ j)) atTop (ν (-1))) := by
  obtain ⟨μ,H,N,hμFin,hμ₀,hμ,hFields,hHM,hNM,hHC,hNC,hArea,hDefect,ν,φ,hφ,hWeak,hAll,hMoving⟩ :=
    exists_selfSimilar_areaBlowup_and_movingArea_of_spacetime_proper_mcf
      hI hT hWin a hCover hChart ha p hp hInv F hFM hTrack hF hFrame hFlow
      ν₀ hν₀ hD hInitial y scales hpos hzero
  let k (j : ℕ) := scales (φ j)
  let δ (z : ℝ × M) := ‖H z + (2 * (T - z.1))⁻¹ • N z‖ ^ 2
  have hEnergy (s : ℝ) (hs : s < (-1 : ℝ)) (R : ℝ) (_ : 0 < R) :
      Tendsto (fun j ↦ parabolicDefectBallEnergy y T (k j) F (fun t ↦ μ t) δ s (-1) R)
        atTop (𝓝 0) :=
    (hDefect s (-1) hs.le (by norm_num) R).comp hφ.tendsto_atTop
  obtain ⟨η,τ,hη,hτ,hτL,hLow⟩ :=
    exists_parabolic_lowDefectTime_subsequence y T k F (fun t ↦ μ t) δ hEnergy
  have hWindow (j : ℕ) : τ j ∈ Icc (-2 : ℝ) (-1) := by
    have hWidth : 1/((j:ℝ)+1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      simp
    exact ⟨by linarith [(hτ j).1],(hτ j).2⟩
  refine ⟨μ,H,N,hμFin,hμ₀,hμ,hFields,hHM,hNM,hHC,hNC,ν,φ,hφ,hWeak,hAll,
    η,τ,hη,hτ,hτL,?_,hLow,hMoving η hη.tendsto_atTop τ (.of_forall hWindow)⟩
  have hP := eventually_parabolicPreterminalTimeSet_contains_Icc
    (a := -2) (b := -1) hT (by norm_num) k
    (fun j ↦ hpos (φ j)) (hzero.comp hφ.tendsto_atTop)
  filter_upwards [hη.tendsto_atTop.eventually hP] with j hj
  exact hj (hWindow j)

end LeanGeometry.Ilmanen1995
