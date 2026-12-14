module

public import LeanGeometry.Ilmanen1995.MCFSquaredTestSlope
public import LeanGeometry.Ilmanen1995.TerminalGaussianDissipation
public import LeanGeometry.Ilmanen1995.ParabolicDefectEnergy

/-! # Weak area blowup and vanishing local defect of the same material flow -/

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

/-- For any prescribed positive zoom sequence, a preterminal spacetime-proper
smooth MCF admits all-negative-time weak area blowup and has vanishing
unweighted shrinker defect on each fixed negative cylinder. Both conclusions
use the same material Gram kernel. The defect converges along the whole
zoom sequence, including the extracted subsequence. -/
public theorem exists_prescribed_zoom_blowup_data_of_spacetime_proper_mcf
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
        N (s,p l z) = (Submodule.span ℝ (range (fun i ↦ fderiv ℝ (fun w ↦ F (s,p l w)) z (frame i))))ᗮ.starProjection
          (F (s,p l z) - y)) ∧
      Measurable H ∧ Measurable N ∧
      ContinuousOn H (I ×ˢ univ) ∧ ContinuousOn N (I ×ˢ univ) ∧
      (∀ t ∈ Ico 0 T, ∀ x : E, ∀ r > 0, ((μ t).map (fun z ↦ F (t,z)))
        (Metric.ball x r) ≤ ENNReal.ofReal (gaussianBallGrowthConstant * D * r ^ 2)) ∧
      (let m (t : ℝ) : Measure E := (μ t).map (fun x ↦ F (t,x))
       ∃ (ν : ℝ → Measure E) (φ : ℕ → ℕ), StrictMono φ ∧ IsWeakAreaBlowupAt (Ico 0 T) m y T ν ∧
        ∀ t < 0, VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (scales (φ j)) m t)
          atTop (ν t) ∧
          ∀ (x : E) (r : ℝ), 0 < r →
            ν t (Metric.ball x r) ≤ ENNReal.ofReal (gaussianBallGrowthConstant * D * r ^ 2)) ∧
      (let δ (z : ℝ × M) := ‖H z + (2 * (T - z.1))⁻¹ • N z‖ ^ 2
       ∀ (u v : ℝ), u ≤ v → v < 0 → ∀ R : ℝ,
         Tendsto (fun j ↦ parabolicDefectBallEnergy y T (scales j) F
           (fun t ↦ μ t) δ u v R) atTop (𝓝 0)) := by
  obtain ⟨μ,hμFin,hμ₀,hμ,hArea,hBlowup⟩ := exists_weakAreaBlowupAt_and_area_ratio_of_spacetime_proper_mcf
    hI hT hWin a hCover hChart ha p hp hInv F hFM hTrack hF hFrame hFlow ν₀ hν₀ hD hInitial y scales hpos hzero
  obtain ⟨ρ,H,N,_,_,hρ,hHN,hHM,hNM,hHC,hNC,_,_,hTail⟩ :=
    exists_terminal_gaussian_dissipation_of_spacetime_proper_mcf
      hI hT hWin a hCover hChart (fun j l ↦ (ha j l).of_le (by norm_num))
      p hp hInv F hFM hTrack hF hFrame hFlow ν₀ hν₀ y hD (hInitial y)
  have hSame (t : ℝ) (ht : t ∈ I) : μ t = ρ t := by
    apply measure_eq_of_restrict_countable_cover_eq (fun l ↦ (a l).source)
      (fun l ↦ (a l).open_source.measurableSet)
    · rw [hCover, Measure.restrict_univ]
    · rw [hCover, Measure.restrict_univ]
    · exact fun l ↦ (hμ t ht l).trans (hρ t ht l).symm
  refine ⟨μ,H,N,hμFin,hμ₀,hμ,hHN,hHM,hNM,hHC,hNC,hArea,hBlowup,?_⟩
  intro δ u v huv hv R
  have hLo : Tendsto (fun j ↦ T + (scales j)^2*u) atTop (𝓝 T) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero] using
      (tendsto_const_nhds (x := T)).add ((hzero.pow 2).mul_const u)
  have hWin' : ∀ᶠ j in atTop, Ioc (T+(scales j)^2*u) (T+(scales j)^2*v) ⊆ I := by
    filter_upwards [hLo.eventually (eventually_gt_nhds hT)] with j hj
    intro s hs
    have hUpper : T + (scales j)^2*v < T := by
      have h := mul_neg_of_pos_of_neg (pow_pos (hpos j) 2) hv
      linarith
    exact hWin ⟨(hj.trans hs.1).le, hs.2.trans_lt hUpper⟩
  refine tendsto_parabolicDefectBallEnergy_of_gaussian_tail y T huv hv R F hFM
    (fun t ↦ μ t) δ (fun _ ↦ sq_nonneg _) scales hpos ?_
  have hTail' := hTail u v hv scales hpos hzero
  change Tendsto (fun j ↦ gaussianMaterialDefectOn y T F (fun t ↦ ρ t) δ
    (T+(scales j)^2*u) (T+(scales j)^2*v)) atTop (𝓝 0) at hTail'
  apply hTail'.congr'
  filter_upwards [hWin'] with j hj
  unfold gaussianMaterialDefectOn
  refine setLIntegral_congr_fun measurableSet_Ioc (fun s hs ↦ ?_)
  exact congrArg (fun ν : Measure M ↦
    ∫⁻ x, ENNReal.ofReal (backwardGaussian 2 T (F (s,x) - y) s * δ (s,x)) ∂ν)
    (hSame s (hj hs)).symm

/-- The area extraction and the cylinder defect bound on the same Gram
kernel and the actual fields, along the prescribed zoom sequence. -/
public theorem exists_weakAreaBlowupAt_and_vanishing_defect_of_spacetime_proper_mcf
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
        N (s,p l z) = (Submodule.span ℝ (range (fun i ↦ fderiv ℝ (fun w ↦ F (s,p l w)) z (frame i))))ᗮ.starProjection
          (F (s,p l z) - y)) ∧
      Measurable H ∧ Measurable N ∧
      (let m (t : ℝ) : Measure E := (μ t).map (fun x ↦ F (t,x))
       ∃ (ν : ℝ → Measure E) (φ : ℕ → ℕ), StrictMono φ ∧ IsWeakAreaBlowupAt (Ico 0 T) m y T ν ∧
        ∀ t < 0, VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (scales (φ j)) m t)
          atTop (ν t) ∧
          ∀ (x : E) (r : ℝ), 0 < r →
            ν t (Metric.ball x r) ≤ ENNReal.ofReal (gaussianBallGrowthConstant * D * r ^ 2)) ∧
      (let δ (z : ℝ × M) := ‖H z + (2 * (T - z.1))⁻¹ • N z‖ ^ 2
       ∀ (u v : ℝ), u ≤ v → v < 0 → ∀ R : ℝ,
         Tendsto (fun j ↦ parabolicDefectBallEnergy y T (scales j) F
           (fun t ↦ μ t) δ u v R) atTop (𝓝 0)) := by
  obtain ⟨μ,H,N,hμFin,hμ₀,hμ,hHN,hHM,hNM,_,_,_,hBlowup,hDefect⟩ :=
    exists_prescribed_zoom_blowup_data_of_spacetime_proper_mcf
      hI hT hWin a hCover hChart ha p hp hInv F hFM hTrack hF hFrame hFlow
      ν₀ hν₀ hD hInitial y scales hpos hzero
  exact ⟨μ,H,N,hμFin,hμ₀,hμ,hHN,hHM,hNM,hBlowup,hDefect⟩

end LeanGeometry.Ilmanen1995
