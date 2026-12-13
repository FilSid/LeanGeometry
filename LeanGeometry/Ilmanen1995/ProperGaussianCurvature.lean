module

public import LeanGeometry.Ilmanen1995.SpacetimeProperGaussian
public import LeanGeometry.Ilmanen1995.MaterialCurvatureField
public import LeanGeometry.Ilmanen1995.GaussianAnnularAverage
public import LeanGeometry.Ilmanen1995.MaterialKernelCompactMass
import LeanGeometry.Ilmanen1995.MaterialCylinderEnergy
import Mathlib.Topology.Algebra.Group.ContinuousDiv

/-! # Actual Gaussian and curvature cylinder integrals for proper material MCF -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Huisken1990 MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal Manifold MeasureTheory Topology

local notation "Plane" => ℝ × ℝ
local notation "mod" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

/-- Continuous time-dependent chart representatives determine joint
continuity on the full material window. -/
public theorem continuousOn_of_material_chart_representatives
    {M E : Type*} [TopologicalSpace M] [TopologicalSpace E]
    {I : Set ℝ} (hI : IsOpen I) (a : ℕ → OpenPartialHomeomorph M Plane)
    (hCover : (⋃ j, (a j).source) = univ) (p : ℕ → Plane → M)
    (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (F : ℝ × M → E)
    (hF : ∀ l, ContinuousOn (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) (I ×ˢ (a l).target)) :
    ContinuousOn F (I ×ˢ (univ : Set M)) := by
  rw [← hCover, prod_iUnion,
    continuousOn_iUnion_iff_of_isOpen (fun l ↦ hI.prod (a l).open_source)]
  intro l
  have hChart : ContinuousOn (fun z : ℝ × M ↦ (z.1, a l z.2)) (I ×ˢ (a l).source) :=
    continuousOn_fst.prodMk ((a l).continuousOn.comp continuousOn_snd (fun _ hz ↦ hz.2))
  refine ((hF l).comp hChart (fun z hz ↦ ⟨hz.1,(a l).map_source hz.2⟩)).congr ?_
  intro z hz
  change F z = F (z.1,p l (a l z.2))
  rw [hInv l ((a l).map_source hz.2), (a l).left_inv hz.2]

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [LocallyCompactSpace M]
    [ChartedSpace Plane M] [IsManifold mod ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1400000 in
/-- For a smooth immersed surface flow with proper material tracks on closed
windows, the initial material area-ratio bound yields actual Gaussian mass
and dissipation bounds. The same Gram measure and the chart-defined squared
second fundamental form give the genuine open-ball cylinder energy. The
annular slice inequality, when available, yields the quantitative bound
for that energy. The curvature fields are continuous on the material
window, and both squared densities are integrable on each larger ball cut.

The ambient space has arbitrary finite dimension. Smoothness is represented
by the chart extensions on an open neighborhood of the closed time window,
while the velocity law and properness are used only on the flow window.
The initial reference measure is specified by its chart restrictions. -/
public theorem exists_gaussian_curvature_cylinder_with_regular_fields
    {I : Set ℝ} (hI : IsOpen I) {t r : ℝ} (hr : 0 < r) (hTime : 0 ≤ t - r ^ 2)
    (hWin : Icc 0 t ⊆ I)
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ j, (a j).source) = univ)
    (hChart : ∀ j, ContMDiffOn mod mod ∞ (a j).symm (a j).target)
    (ha : ∀ j l, ContDiffOn ℝ 2 ((a j).symm.trans (a l)) ((a j).symm.trans (a l)).source)
    (p : ℕ → Plane → M) (hp : ∀ j, Measurable (p j)) (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (F : ℝ × M → E) (hFM : Measurable F)
    (hTrack : ∀ b ∈ Icc 0 t, IsProperMap (fun q : Icc (0 : ℝ) b × M ↦ (q.1, F (q.1, q.2))))
    (hF : ∀ l, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) (I ×ˢ (a l).target))
    (hFrame : ∀ l z, z ∈ I ×ˢ (a l).target →
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (0,frame i)))
    (hFlow : ∀ l z, z ∈ Icc 0 t ×ˢ (a l).target →
      fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (1,0) =
        chartMeanCurvatureVector (fun w ↦ F (z.1,p l w)) frame z.2)
    (ν₀ : Measure M) (hν₀ : ∀ l, ν₀.restrict (a l).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (0,p l z)) (a l).target)).map (p l))
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, ν₀ {x | ‖F (0,x) - y‖ < q} ≤ ENNReal.ofReal (D * Real.pi * q ^ 2)) :
    ∃ (μ : Kernel ℝ M) (A₂ : ℝ × M → ℝ) (H N : ℝ × M → E), IsSFiniteKernel μ ∧
      μ 0 = ν₀ ∧ (∀ s ∈ I, ∀ l, (μ s).restrict (a l).source =
        (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p l z)) (a l).target)).map (p l)) ∧
      (∀ l s z, s ∈ I → z ∈ (a l).target →
        A₂ (s,p l z) = chartSecondFundamentalSq (fun w ↦ F (s,p l w)) (Module.Basis.finTwoProd ℝ) z) ∧
      (∀ l s z, s ∈ Icc 0 t → z ∈ (a l).target →
        H (s,p l z) = chartMeanCurvatureVector (fun w ↦ F (s,p l w)) frame z ∧
        N (s,p l z) = (Submodule.span ℝ (Set.range (fun i ↦ fderiv ℝ (fun w ↦ F (s,p l w)) z (frame i))))ᗮ.starProjection (F (s,p l z) - y)) ∧
      (ContinuousOn A₂ (I ×ˢ univ) ∧ ContinuousOn H (I ×ˢ univ) ∧
        (∀ z ∈ I ×ˢ (univ : Set M), 0 ≤ A₂ z) ∧
        (∀ s ∈ I, IsFiniteMeasureOnCompacts (μ s)) ∧
        ∀ s ∈ Icc (t-r^2) t,
          IntegrableOn (fun x ↦ A₂ (s,x)) {x | F (s,x) ∈ Metric.ball y (2*r)} (μ s) ∧
          IntegrableOn (fun x ↦ ‖H (s,x)‖ ^ 2) {x | F (s,x) ∈ Metric.ball y (2*r)} (μ s)) ∧
      (let B (s q : ℝ) := {x | ‖F (s,x) - y‖ < q}
       let A (s : ℝ) := ∫ x in B s r, A₂ (s,x) ∂(μ s)
       let H₂ (s : ℝ) := ∫ x in B s (2 * r), ‖H (s,x)‖ ^ 2 ∂(μ s)
       let W (s : ℝ) (x : M) := gaussianDefectIntegrand (t+r^2) s (F (s,x) - y) (H (s,x)) (N (s,x))
       (∀ s ∈ Icc (t-r^2) t, ∀ q > 0,
         (∫⁻ x, ENNReal.ofReal (backwardGaussian 2 (s+q^2) (F (s,x) - y) s) ∂(μ s)) ≤ ENNReal.ofReal D) ∧
       (∀ s ∈ Icc (t-r^2) t, ∀ q > 0,
         μ s (B s q) ≤ ENNReal.ofReal (gaussianBallGrowthConstant * D * q ^ 2)) ∧
       (∫ s in (t-r^2)..t, ∫ x, W s x ∂(μ s)) ≤ D ∧
       (∀ s ∈ Icc (t-r^2) t, IntegrableOn (fun x ↦ A₂ (s,x)) (B s r) (μ s)) ∧
       IntervalIntegrable A volume (t-r^2) t ∧
       (∫ s in (t-r^2)..t, A s) =
         (∫ z in {z | z.1 ∈ Ioc (t-r^2) t ∧ F z ∈ Metric.ball y r}, A₂ z ∂((volume : Measure ℝ) ⊗ₘ μ)) ∧
       (∫ s in (t-r^2)..t, H₂ s) =
         (∫ z in {z | z.1 ∈ Ioc (t-r^2) t ∧ F z ∈ Metric.ball y (2*r)}, ‖H z‖ ^ 2
           ∂((volume : Measure ℝ) ⊗ₘ μ)) ∧
       (r^2)⁻¹ * (∫ s in (t-r^2)..t, H₂ s) ≤ (16 * Real.pi * Real.exp 1 + 8 * gaussianBallGrowthConstant) * D ∧
       ∀ {g : ℝ}, (∀ s ∈ Icc (t-r^2) t,
         A s ≤ H₂ s + 8 * Real.pi * g + 24 * (r^2)⁻¹ * (μ s).real (B s (2*r))) →
         (r^2)⁻¹ * (∫ s in (t-r^2)..t, A s) ≤ 8 * Real.pi * g + integralCurvatureConstant * D ∧
         (0 ≤ g → ∀ ε > 0, (1 - ε) * ((r^2)⁻¹ * (∫ s in (t-r^2)..t, A s)) ≤
           8 * Real.pi * g + integralCurvatureConstant * D / ε)) := by
  let J := Icc (0 : ℝ) t
  let K := Icc (t-r^2) t
  have hKJ : K ⊆ J := fun _ hs ↦ ⟨hTime.trans hs.1, hs.2⟩
  have h00 : (0 : ℝ) ∈ J := ⟨le_rfl, hTime.trans (sub_le_self t (sq_nonneg r))⟩
  have htJ : t ∈ J := ⟨h00.2,le_rfl⟩
  have hFcont := continuousOn_of_material_chart_representatives hI a hCover p hInv F
    (fun l ↦ (hF l).continuousOn)
  have ha' (j l : ℕ) : ContDiffOn ℝ 1 ((a j).symm.trans (a l)) ((a j).symm.trans (a l)).source :=
    (ha j l).of_le (by norm_num)
  obtain ⟨μ,hμFin,hμ,hMass⟩ := exists_material_gramArea_kernel_restrict_compactMass hI a hCover
    ha' p hp hInv F (fun l ↦ (hF l).of_le (by norm_num))
  let : IsSFiniteKernel μ := hμFin
  have hμ₀ : μ 0 = ν₀ := by
    apply measure_eq_of_restrict_countable_cover_eq (fun l ↦ (a l).source)
      (fun l ↦ (a l).open_source.measurableSet)
    · rw [hCover, Measure.restrict_univ]
    · rw [hCover, Measure.restrict_univ]
    · exact fun l ↦ (hμ 0 (hWin h00) l).trans (hν₀ l).symm
  have hImm (l : ℕ) (s : ℝ) (z : Plane) (hs : s ∈ I) (hz : z ∈ (a l).target) :
      Injective (fderiv ℝ (fun w ↦ F (s,p l w)) z) := by
    have hAt := ((hF l).differentiableOn (by norm_num)).differentiableAt
      ((hI.prod (a l).open_target).mem_nhds (show (s,z) ∈ I ×ˢ (a l).target from ⟨hs,hz⟩))
    have hDer (v : Plane) : fderiv ℝ (fun w ↦ F (s,p l w)) z v =
        fderiv ℝ (fun w : ℝ × Plane ↦ F (w.1,p l w.2)) (s,z) (0,v) :=
      DFunLike.congr_fun (hAt.hasFDerivAt.comp z (hasFDerivAt_prodMk_right s z)).fderiv v
    have hEq : (⇑(Module.Basis.finTwoProd ℝ)) = frame := by
      funext i
      fin_cases i <;> simp
    let b := Module.Basis.finTwoProd ℝ
    let L := (fderiv ℝ (fun w ↦ F (s,p l w)) z).toLinearMap
    have hLin : LinearIndependent ℝ (fun i ↦ L (b i)) := by
      simpa only [b, L, ContinuousLinearMap.coe_coe, hEq, hDer] using hFrame l (s,z) ⟨hs,hz⟩
    have hh := b.injective_constr_of_linearIndependent (R₂ := ℝ) hLin
    rw [b.constr_self] at hh
    exact hh
  obtain ⟨A₂,hA₂,hA₂₀,hA₂Chart⟩ := exists_continuousOn_material_secondFundamentalSq
    hI a hCover ha p hInv F hF hImm
  have hCov (x : M) : ∃ l, x ∈ (a l).source :=
    mem_iUnion.mp (show x ∈ ⋃ l, (a l).source from hCover ▸ mem_univ x)
  obtain ⟨N₀,H₀,hN₀,hH₀,hNChart,hHChart,hNBound⟩ :=
    exists_materialNormalPosition_velocity hI a p hInv ha' hCov F y hF hFrame
  let N := (I ×ˢ (univ : Set M)).indicator N₀
  let H := (I ×ˢ (univ : Set M)).indicator H₀
  have hMeas : Measurable H ∧ Measurable N := by
    classical
    refine ⟨?_,?_⟩
    · change Measurable ((I ×ˢ (univ : Set M)).indicator H₀)
      rw [← piecewise_eq_indicator]
      exact hH₀.measurable_piecewise continuousOn_const (hI.prod isOpen_univ).measurableSet
    · change Measurable ((I ×ˢ (univ : Set M)).indicator N₀)
      rw [← piecewise_eq_indicator]
      exact hN₀.measurable_piecewise continuousOn_const (hI.prod isOpen_univ).measurableSet
  have hH' : EqOn H H₀ (I ×ˢ univ) := fun z hz ↦ indicator_of_mem hz _
  have hN' : EqOn N N₀ (I ×ˢ univ) := fun z hz ↦ indicator_of_mem hz _
  let G (z : ℝ × M) := F z - y
  have hNg (z : ℝ × M) : ‖N z‖ ≤ ‖F z - y‖ := by
    by_cases hz : z ∈ I ×ˢ (univ : Set M)
    · rw [hN' hz]
      exact hNBound z hz
    · rw [show N z = 0 from indicator_of_notMem hz _, norm_zero]
      exact norm_nonneg _
  have hCut (u : ℝ) (hu : u ∈ J) (T : ℝ) (hT : u < T) (j : ℕ) :
    let Φ (s : ℝ) (x : M) := ENNReal.ofReal (backwardGaussian 2 T (G (s,x)) s)
    let W (s : ℝ) (x : M) := ENNReal.ofReal (gaussianDefectIntegrand T s (G (s,x)) (H (s,x)) (N (s,x)))
    let d (s : ℝ) (x : M) := ‖G (s,x)‖ ^ 2 + 4 * s
    (∫⁻ x, Φ u x * expandingParabolicCutoff j (d u x) ∂(μ u)) +
      (∫⁻ s in Ioc 0 u, ∫⁻ x, W s x * expandingParabolicCutoff j (d s x) ∂(μ s)) ≤
      ∫⁻ x, Φ 0 x * expandingParabolicCutoff j (d 0 x) ∂(μ 0) := by
    dsimp only
    have hJJ : Icc 0 u ⊆ J := Icc_subset_Icc_right hu.2
    let e : (Icc (0 : ℝ) u × E) ≃ₜ (Icc (0 : ℝ) u × E) :=
      Homeomorph.prodCongr (Homeomorph.refl _) (Homeomorph.subRight y)
    have hTrackG : IsProperMap (fun q : Icc (0 : ℝ) u × M ↦ (q.1, G (q.1, q.2))) :=
      e.isHomeomorph.isProperMap.comp (hTrack u hu)
    have hGF (l : ℕ) : ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ G (z.1,p l z.2)) (I ×ˢ (a l).target) :=
      (hF l).sub contDiffOn_const
    have hGFrame (l : ℕ) (z : ℝ × Plane) (hz : z ∈ I ×ˢ (a l).target) :
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun z : ℝ × Plane ↦ G (z.1,p l z.2)) z (0,frame i)) := by
      simpa only [G, fderiv_sub_const] using hFrame l z hz
    have hGFlow (l : ℕ) (z : ℝ × Plane) (hz : z ∈ Icc 0 u ×ˢ (a l).target) :
      fderiv ℝ (fun w : ℝ × Plane ↦ G (w.1,p l w.2)) z (1,0) =
        chartMeanCurvatureVector (fun w ↦ G (z.1,p l w)) frame z.2 := by
      simpa only [G, fderiv_sub_const, chartMeanCurvatureVector_sub_const] using hFlow l z ⟨hJJ hz.1,hz.2⟩
    have hGμ (s : ℝ) (hs : s ∈ I) (l : ℕ) : (μ s).restrict (a l).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ G (s,p l z)) (a l).target)).map (p l) := by
      simpa only [G, coareaAreaDensity_sub_const] using hμ s hs l
    have hGN (l : ℕ) (s : ℝ) (hs : s ∈ I) (z : Plane) (hz : z ∈ (a l).target) :
        N (s,p l z) = (Submodule.span ℝ (Set.range (fun i ↦ fderiv ℝ (fun w ↦ G (s,p l w)) z (frame i))))ᗮ.starProjection (G (s,p l z)) := by
      rw [hN' ⟨hs,mem_univ _⟩, hNChart l s hs z hz]
      simp only [G, fderiv_sub_const]
    have hGH (l : ℕ) (s : ℝ) (hs : s ∈ I) (z : Plane) (hz : z ∈ (a l).target) :
        H (s,p l z) = fderiv ℝ (fun w : ℝ × Plane ↦ G (w.1,p l w.2)) (s,z) (1,0) := by
      rw [hH' ⟨hs,mem_univ _⟩, hHChart l s hs z hz]
      simp only [G, fderiv_sub_const]
    have hh := (gaussian_normalized_cutoff_of_spacetime_proper_mcf hI hu.1 hT (hJJ.trans hWin)
      μ G hTrackG a hCover hChart ha' p hp hInv hGF hGFrame hGFlow hGμ
      (hFcont.sub continuousOn_const) N H (hN₀.congr hN') (hH₀.congr hH') hGN hGH j).2
    exact hh
  have hInitialμ : ∀ q > 0, μ 0 {x | ‖F (0,x) - y‖ < q} ≤ ENNReal.ofReal (D * Real.pi * q ^ 2) := by
    rw [hμ₀]
    exact hInitial
  obtain ⟨hGrowth,hWi,hWt,hDiss⟩ := gaussian_cylinder_inputs_of_localized_cutoffs
    μ F H N hFM hMeas.1 hMeas.2 y hr hTime hD hInitialμ hCut
  let B (s q : ℝ) := {x | ‖F (s,x) - y‖ < q}
  let A (s : ℝ) := ∫ x in B s r, A₂ (s,x) ∂(μ s)
  let H₂ (s : ℝ) := ∫ x in B s (2*r), ‖H (s,x)‖ ^ 2 ∂(μ s)
  have hReg (q : ℝ) (f : ℝ × M → ℝ)
      (hf : ContinuousOn f (K ×ˢ univ)) (hfp : ∀ z ∈ K ×ˢ (univ : Set M), 0 ≤ f z) :
      (∀ s ∈ K, IntegrableOn (fun x ↦ f (s,x)) {x | F (s,x) ∈ Metric.ball y q} (μ s)) ∧
      IntervalIntegrable (fun s ↦ ∫ x in {x | F (s,x) ∈ Metric.ball y q}, f (s,x) ∂(μ s))
        volume (t-r^2) t ∧
      (∫ s in (t-r^2)..t, ∫ x in {x | F (s,x) ∈ Metric.ball y q}, f (s,x) ∂(μ s)) =
        (∫ z in {z | z.1 ∈ Ioc (t-r^2) t ∧ F z ∈ Metric.ball y q}, f z ∂((volume : Measure ℝ) ⊗ₘ μ)) := by
    obtain ⟨L,hL,hInto⟩ := exists_compact_material_set_of_spacetime_proper
      (F := fun (s : J) x ↦ F (s,x)) (hTrack t htJ) (I := univ) isCompact_univ (isCompact_closedBall y q)
    exact integrable_on_material_openBall_cylinder_of_compact_control μ F
      (sub_le_self _ (sq_nonneg r)) y q (hFM Metric.isOpen_ball.measurableSet) hL
      (fun s hs x hx ↦ hInto ⟨s,hKJ hs⟩ (mem_univ _) x (Metric.ball_subset_closedBall hx))
      (fun K' hK' ↦ hMass K K' isCompact_Icc (hKJ.trans hWin) hK') f hf hfp
  have hBall (s q : ℝ) : {x | F (s,x) ∈ Metric.ball y q} = B s q := by
    ext x
    simp [Metric.mem_ball, dist_eq_norm, B]
  obtain ⟨hAs,hAt,hAEq⟩ := hReg r A₂ (hA₂.mono (prod_mono_left (hKJ.trans hWin)))
    (fun z hz ↦ hA₂₀ z ⟨hWin (hKJ hz.1),hz.2⟩)
  obtain ⟨hHs,hHt,hHEq⟩ := hReg (2*r) (fun z ↦ ‖H z‖ ^ 2)
    (((hH₀.congr hH').mono (prod_mono_left (hKJ.trans hWin))).norm.pow 2) (fun z _ ↦ sq_nonneg _)
  simp only [hBall] at hAs hAt hAEq hHs hHt hHEq
  have hGMeas (s : ℝ) : Measurable (fun x : M ↦ F (s,x) - y) :=
    (hFM.sub_const y).comp (measurable_const.prodMk measurable_id)
  have hGrowthBall (s : ℝ) (hs : s ∈ K) (q : ℝ) (hq : 0 < q) :
      μ s (B s q) ≤ ENNReal.ofReal (gaussianBallGrowthConstant * D * q ^ 2) :=
    measure_norm_lt_le_of_backwardGaussian_two (μ s) _ (hGMeas s) hq (hGrowth s hs q hq)
  have hHAvg : (r^2)⁻¹ * (∫ s in (t-r^2)..t, H₂ s) ≤
      (16 * Real.pi * Real.exp 1 + 8 * gaussianBallGrowthConstant) * D :=
    average_mean_sq_le_of_uniform_gaussian_mass hr hD μ (fun s x ↦ G (s,x))
      (fun s x ↦ N (s,x)) (fun s x ↦ H (s,x)) (fun s _ ↦ hGMeas s)
      (fun s _ x ↦ hNg (s,x)) hGrowth hHs hWi hHt hWt hDiss
  refine ⟨μ,A₂,H,N,hμFin,hμ₀,hμ,hA₂Chart,?_,?_,hGrowth,hGrowthBall,hDiss,
    hAs,hAt,hAEq,hHEq,hHAvg,?_⟩
  · intro l s z hs hz
    rw [hH' ⟨hWin hs,mem_univ _⟩, hN' ⟨hWin hs,mem_univ _⟩,
      hHChart l s (hWin hs) z hz, hNChart l s (hWin hs) z hz, hFlow l (s,z) ⟨hs,hz⟩]
    exact ⟨rfl,rfl⟩
  · refine ⟨hA₂,hH₀.congr hH',hA₂₀,fun s hs ↦
      isFiniteMeasureOnCompacts_of_uniform_material_mass (μ := fun s ↦ μ s) hMass hs,?_⟩
    intro s hs
    have hABig := (hReg (2*r) A₂ (hA₂.mono (prod_mono_left (hKJ.trans hWin)))
      (fun z hz ↦ hA₂₀ z ⟨hWin (hKJ hz.1),hz.2⟩)).1 s hs
    exact ⟨hABig,by simpa only [hBall] using hHs s hs⟩
  · intro g hSlice
    have hAvg := average_curvature_le_of_annular_slice_ae hr hD μ (fun s x ↦ G (s,x))
      (fun s x ↦ N (s,x)) (fun s x ↦ H (s,x)) A (fun s _ ↦ hGMeas s)
      (fun s _ x ↦ hNg (s,x)) hGrowth hAt hHs hWi hHt hWt hDiss hSlice
    refine ⟨hAvg, fun hg ↦ ?_⟩
    have hA₀ : 0 ≤ (r^2)⁻¹ * (∫ s in (t-r^2)..t, A s) :=
      mul_nonneg (inv_nonneg.mpr (sq_nonneg r)) (intervalIntegral.integral_nonneg
        (sub_le_self t (sq_nonneg r)) (fun s hs ↦ setIntegral_nonneg
          (measurableSet_lt (hGMeas s).norm measurable_const) (fun x _ ↦ hA₂₀ (s,x)
            ⟨hWin (hKJ hs),mem_univ _⟩)))
    exact curvature_bound_for_all_parameters_of_annular_average hA₀ hD hg hAvg

/-- For a smooth immersed surface flow with proper material tracks on closed
windows, the initial material area-ratio bound yields actual Gaussian mass
and dissipation bounds. The same Gram measure and the chart-defined squared
second fundamental form give the genuine open-ball cylinder energy. The
annular slice inequality, when available, yields the quantitative bound
for that energy.

The ambient space has arbitrary finite dimension. Smoothness is represented
by the chart extensions on an open neighborhood of the closed time window,
while the velocity law and properness are used only on the flow window.
The initial reference measure is specified by its chart restrictions. -/
public theorem exists_gaussian_curvature_cylinder_of_spacetime_proper_mcf
    {I : Set ℝ} (hI : IsOpen I) {t r : ℝ} (hr : 0 < r) (hTime : 0 ≤ t - r ^ 2)
    (hWin : Icc 0 t ⊆ I)
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ j, (a j).source) = univ)
    (hChart : ∀ j, ContMDiffOn mod mod ∞ (a j).symm (a j).target)
    (ha : ∀ j l, ContDiffOn ℝ 2 ((a j).symm.trans (a l)) ((a j).symm.trans (a l)).source)
    (p : ℕ → Plane → M) (hp : ∀ j, Measurable (p j)) (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (F : ℝ × M → E) (hFM : Measurable F)
    (hTrack : ∀ b ∈ Icc 0 t, IsProperMap (fun q : Icc (0 : ℝ) b × M ↦ (q.1, F (q.1, q.2))))
    (hF : ∀ l, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) (I ×ˢ (a l).target))
    (hFrame : ∀ l z, z ∈ I ×ˢ (a l).target →
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (0,frame i)))
    (hFlow : ∀ l z, z ∈ Icc 0 t ×ˢ (a l).target →
      fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (1,0) =
        chartMeanCurvatureVector (fun w ↦ F (z.1,p l w)) frame z.2)
    (ν₀ : Measure M) (hν₀ : ∀ l, ν₀.restrict (a l).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (0,p l z)) (a l).target)).map (p l))
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, ν₀ {x | ‖F (0,x) - y‖ < q} ≤ ENNReal.ofReal (D * Real.pi * q ^ 2)) :
    ∃ (μ : Kernel ℝ M) (A₂ : ℝ × M → ℝ) (H N : ℝ × M → E), IsSFiniteKernel μ ∧
      μ 0 = ν₀ ∧ (∀ s ∈ I, ∀ l, (μ s).restrict (a l).source =
        (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p l z)) (a l).target)).map (p l)) ∧
      (∀ l s z, s ∈ I → z ∈ (a l).target →
        A₂ (s,p l z) = chartSecondFundamentalSq (fun w ↦ F (s,p l w)) (Module.Basis.finTwoProd ℝ) z) ∧
      (∀ l s z, s ∈ Icc 0 t → z ∈ (a l).target →
        H (s,p l z) = chartMeanCurvatureVector (fun w ↦ F (s,p l w)) frame z ∧
        N (s,p l z) = (Submodule.span ℝ (Set.range (fun i ↦ fderiv ℝ (fun w ↦ F (s,p l w)) z (frame i))))ᗮ.starProjection (F (s,p l z) - y)) ∧
      (let B (s q : ℝ) := {x | ‖F (s,x) - y‖ < q}
       let A (s : ℝ) := ∫ x in B s r, A₂ (s,x) ∂(μ s)
       let H₂ (s : ℝ) := ∫ x in B s (2 * r), ‖H (s,x)‖ ^ 2 ∂(μ s)
       let W (s : ℝ) (x : M) := gaussianDefectIntegrand (t+r^2) s (F (s,x) - y) (H (s,x)) (N (s,x))
       (∀ s ∈ Icc (t-r^2) t, ∀ q > 0,
         (∫⁻ x, ENNReal.ofReal (backwardGaussian 2 (s+q^2) (F (s,x) - y) s) ∂(μ s)) ≤ ENNReal.ofReal D) ∧
       (∀ s ∈ Icc (t-r^2) t, ∀ q > 0,
         μ s (B s q) ≤ ENNReal.ofReal (gaussianBallGrowthConstant * D * q ^ 2)) ∧
       (∫ s in (t-r^2)..t, ∫ x, W s x ∂(μ s)) ≤ D ∧
       (∀ s ∈ Icc (t-r^2) t, IntegrableOn (fun x ↦ A₂ (s,x)) (B s r) (μ s)) ∧
       IntervalIntegrable A volume (t-r^2) t ∧
       (∫ s in (t-r^2)..t, A s) =
         (∫ z in {z | z.1 ∈ Ioc (t-r^2) t ∧ F z ∈ Metric.ball y r}, A₂ z ∂((volume : Measure ℝ) ⊗ₘ μ)) ∧
       (∫ s in (t-r^2)..t, H₂ s) =
         (∫ z in {z | z.1 ∈ Ioc (t-r^2) t ∧ F z ∈ Metric.ball y (2*r)}, ‖H z‖ ^ 2
           ∂((volume : Measure ℝ) ⊗ₘ μ)) ∧
       (r^2)⁻¹ * (∫ s in (t-r^2)..t, H₂ s) ≤ (16 * Real.pi * Real.exp 1 + 8 * gaussianBallGrowthConstant) * D ∧
       ∀ {g : ℝ}, (∀ s ∈ Icc (t-r^2) t,
         A s ≤ H₂ s + 8 * Real.pi * g + 24 * (r^2)⁻¹ * (μ s).real (B s (2*r))) →
         (r^2)⁻¹ * (∫ s in (t-r^2)..t, A s) ≤ 8 * Real.pi * g + integralCurvatureConstant * D ∧
         (0 ≤ g → ∀ ε > 0, (1 - ε) * ((r^2)⁻¹ * (∫ s in (t-r^2)..t, A s)) ≤
           8 * Real.pi * g + integralCurvatureConstant * D / ε)) := by
  obtain ⟨μ,A₂,H,N,hFin,h₀,hμ,hAChart,hHN,_,hBounds⟩ :=
    exists_gaussian_curvature_cylinder_with_regular_fields hI hr hTime hWin a hCover hChart ha
      p hp hInv F hFM hTrack hF hFrame hFlow ν₀ hν₀ y hD hInitial
  exact ⟨μ,A₂,H,N,hFin,h₀,hμ,hAChart,hHN,hBounds⟩

end LeanGeometry.Ilmanen1995
