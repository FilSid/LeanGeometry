module

public import LeanGeometry.Ilmanen1995.ProperGaussianCurvature
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Instances.Rat

/-! # Gaussian dissipation up to a finite flow time -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Huisken1990 MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal Manifold MeasureTheory Topology

/-- The integrals of a finite preterminal density over fixed negative
parabolic time windows tend to zero. The scales need not be monotone. -/
public theorem tendsto_setLIntegral_parabolic_preterminal_window {T a b : ℝ}
    (hT : 0 < T) (hb : b < 0) {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    (hfin : (∫⁻ s in Ioo 0 T, w s) ≠ (⊤ : ℝ≥0∞)) (scale : ℕ → ℝ)
    (hscale : ∀ j, 0 < scale j) (hzero : Tendsto scale atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫⁻ s in Ioc (T + (scale j)^2 * a) (T + (scale j)^2 * b), w s)
      atTop (𝓝 0) := by
  let l (j : ℕ) := T + (scale j)^2 * a
  let u (j : ℕ) := T + (scale j)^2 * b
  let J (j : ℕ) := Ioc (l j) (u j)
  have hl : Tendsto l atTop (𝓝 T) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero] using
      (tendsto_const_nhds (x := T)).add ((hzero.pow 2).mul_const a)
  have hInto : ∀ᶠ j in atTop, J j ⊆ Ioo 0 T := by
    filter_upwards [hl.eventually (eventually_gt_nhds hT)] with j hj
    intro s hs
    have hu : u j < T := by
      dsimp only [u]
      have h := mul_neg_of_pos_of_neg (pow_pos (hscale j) 2) hb
      linarith
    exact ⟨hj.trans hs.1, hs.2.trans_lt hu⟩
  have hDCT : Tendsto (fun j ↦ ∫⁻ s, (J j).indicator w s ∂(volume.restrict (Ioo 0 T)))
      atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := volume.restrict (Ioo 0 T))]
    refine tendsto_lintegral_filter_of_dominated_convergence w
      (.of_forall fun j ↦ hw.indicator measurableSet_Ioc)
      (.of_forall fun j ↦ .of_forall fun s ↦ indicator_le_self' (fun _ _ ↦ bot_le) s)
      hfin ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
    apply tendsto_const_nhds.congr'
    filter_upwards [hl.eventually (eventually_gt_nhds hs.2)] with j hj
    exact (indicator_of_notMem (fun hm : s ∈ J j ↦ (not_lt_of_ge hj.le) hm.1) w).symm
  apply hDCT.congr'
  filter_upwards [hInto] with j hj
  rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset hj]

/-- A bound for every closed endpoint below the terminal time bounds the
integral on the entire preterminal open interval. -/
private theorem lintegral_preterminal_le {T : ℝ} {w : ℝ → ℝ≥0∞} {C : ℝ≥0∞}
    (h : ∀ t ∈ Ico 0 T, (∫⁻ s in Ioc 0 t, w s) ≤ C) :
    (∫⁻ s in Ioo 0 T, w s) ≤ C := by
  let B := {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) T}
  have hUnion : (⋃ q : B, Ioc (0 : ℝ) (q.1 : ℝ)) = Ioo 0 T := by
    ext s
    constructor
    · intro hs
      obtain ⟨q, hq⟩ := mem_iUnion.mp hs
      exact ⟨hq.1, hq.2.trans_lt q.2.2⟩
    · intro hs
      obtain ⟨q, hsq, hqT⟩ := exists_rat_btwn hs.2
      exact mem_iUnion.mpr ⟨⟨q,hs.1.trans hsq,hqT⟩,hs.1,hsq.le⟩
  have hDirected : Directed (· ⊆ ·) (fun q : B ↦ Ioc (0 : ℝ) (q.1 : ℝ)) := by
    intro i j
    rcases le_total (i.1 : ℝ) j.1 with hij | hji
    · exact ⟨j, Ioc_subset_Ioc_right hij, Subset.rfl⟩
    · exact ⟨i, Subset.rfl, Ioc_subset_Ioc_right hji⟩
  rw [← hUnion, setLIntegral_iUnion_of_directed w hDirected]
  exact iSup_le fun q ↦ h q.1 ⟨q.2.1.le,q.2.2⟩

local notation "Plane" => ℝ × ℝ
local notation "mod" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold mod ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1200000 in
/-- The Gaussian with pole `(y,T)` controls the dissipation of the actual
material mean curvature and normal position up to the open terminal time.
Only the preceding closed intervals require a proper track. The material
fields are specified in the charts of the flow. -/
public theorem gaussian_mass_add_dissipation_before_terminal_of_spacetime_proper_mcf
    {I : Set ℝ} (hI : IsOpen I) {T : ℝ} (hWin : Ico 0 T ⊆ I)
    (μ : Kernel ℝ M) [IsSFiniteKernel μ] (F : ℝ × M → E)
    (hTrack : ∀ t ∈ Ico 0 T, IsProperMap (fun q : Icc (0 : ℝ) t × M ↦ (q.1, F (q.1, q.2))))
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ j, (a j).source) = univ)
    (hChart : ∀ j, ContMDiffOn mod mod ∞ (a j).symm (a j).target)
    (ha : ∀ j l, ContDiffOn ℝ 1 ((a j).symm.trans (a l)) ((a j).symm.trans (a l)).source)
    (p : ℕ → Plane → M) (hp : ∀ j, Measurable (p j)) (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (hF : ∀ l, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) (I ×ˢ (a l).target))
    (hFrame : ∀ l z, z ∈ I ×ˢ (a l).target →
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (0,frame i)))
    (hFlow : ∀ l z, z ∈ Ico 0 T ×ˢ (a l).target →
      fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (1,0) =
        chartMeanCurvatureVector (fun w ↦ F (z.1,p l w)) frame z.2)
    (hμ : ∀ s ∈ I, ∀ l, (μ s).restrict (a l).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p l z)) (a l).target)).map (p l))
    (hFC : ContinuousOn F (I ×ˢ univ)) (hFM : Measurable F)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, μ 0 {x | ‖F (0,x) - y‖ < q} ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (H N : ℝ × M → E)
    (hHC : ContinuousOn H (I ×ˢ univ)) (hNC : ContinuousOn N (I ×ˢ univ))
    (hHM : Measurable H) (hNM : Measurable N)
    (hH : ∀ l s, s ∈ I → ∀ z ∈ (a l).target, H (s,p l z) =
      fderiv ℝ (fun w : ℝ × Plane ↦ F (w.1,p l w.2)) (s,z) (1,0))
    (hN : ∀ l s, s ∈ I → ∀ z ∈ (a l).target, N (s,p l z) =
      (Submodule.span ℝ (range (fun i ↦ fderiv ℝ (fun w ↦ F (s,p l w)) z (frame i))))ᗮ.starProjection
        (F (s,p l z) - y)) :
    let W (s : ℝ) (x : M) := ENNReal.ofReal
      (gaussianDefectIntegrand T s (F (s,x) - y) (H (s,x)) (N (s,x)))
    (∀ t ∈ Ico 0 T,
      (∫⁻ x, ENNReal.ofReal (backwardGaussian 2 T (F (t,x) - y) t) ∂(μ t)) +
        (∫⁻ s in Ioc 0 t, ∫⁻ x, W s x ∂(μ s)) ≤ ENNReal.ofReal D) ∧
    (∫⁻ s in Ioo 0 T, ∫⁻ x, W s x ∂(μ s)) ≤ ENNReal.ofReal D := by
  intro W
  let G (z : ℝ × M) := F z - y
  have hBound (t : ℝ) (ht : t ∈ Ico 0 T) :
      (∫⁻ x, ENNReal.ofReal (backwardGaussian 2 T (F (t,x) - y) t) ∂(μ t)) +
        (∫⁻ s in Ioc 0 t, ∫⁻ x, W s x ∂(μ s)) ≤ ENNReal.ofReal D := by
    have hWin' : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1,hs.2.trans_lt ht.2⟩
    let shift : (Icc (0 : ℝ) t × E) ≃ₜ (Icc (0 : ℝ) t × E) :=
      Homeomorph.prodCongr (Homeomorph.refl _) (Homeomorph.subRight y)
    have hTrackG : IsProperMap (fun q : Icc (0 : ℝ) t × M ↦ (q.1, G (q.1,q.2))) :=
      shift.isHomeomorph.isProperMap.comp (hTrack t ht)
    have hGF (l : ℕ) : ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ G (z.1,p l z.2))
        (I ×ˢ (a l).target) :=
      (hF l).sub contDiffOn_const
    have hGFrame (l : ℕ) (z : ℝ × Plane) (hz : z ∈ I ×ˢ (a l).target) :
        LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun z ↦ G (z.1,p l z.2)) z (0,frame i)) := by
      simpa only [G,fderiv_sub_const] using hFrame l z hz
    have hGFlow (l : ℕ) (z : ℝ × Plane) (hz : z ∈ Icc 0 t ×ˢ (a l).target) :
        fderiv ℝ (fun w : ℝ × Plane ↦ G (w.1,p l w.2)) z (1,0) =
          chartMeanCurvatureVector (fun w ↦ G (z.1,p l w)) frame z.2 := by
      simpa only [G,fderiv_sub_const,chartMeanCurvatureVector_sub_const] using
        hFlow l z ⟨hWin' hz.1,hz.2⟩
    have hGμ (s : ℝ) (hs : s ∈ I) (l : ℕ) : (μ s).restrict (a l).source =
        (volume.withDensity (coareaAreaDensity (fun z ↦ G (s,p l z)) (a l).target)).map (p l) := by
      simpa only [G,coareaAreaDensity_sub_const] using hμ s hs l
    have hGN (l : ℕ) (s : ℝ) (hs : s ∈ I) (z : Plane) (hz : z ∈ (a l).target) :
        N (s,p l z) =
          (Submodule.span ℝ (range (fun i ↦ fderiv ℝ (fun w ↦ G (s,p l w)) z (frame i))))ᗮ.starProjection
            (G (s,p l z)) := by
      simpa only [G,fderiv_sub_const] using hN l s hs z hz
    have hGH (l : ℕ) (s : ℝ) (hs : s ∈ I) (z : Plane) (hz : z ∈ (a l).target) :
        H (s,p l z) = fderiv ℝ (fun w : ℝ × Plane ↦ G (w.1,p l w.2)) (s,z) (1,0) := by
      simpa only [G,fderiv_sub_const] using hH l s hs z hz
    apply gaussian_mass_add_dissipation_le_of_cutoff_and_initial_ratio μ F H N hFM hHM hNM y
      ht.1 ht.2 hD hInitial
    intro j
    exact (gaussian_normalized_cutoff_of_spacetime_proper_mcf hI ht.1 ht.2 (hWin'.trans hWin)
      μ G hTrackG a hCover hChart ha p hp hInv hGF hGFrame hGFlow hGμ
      (hFC.sub continuousOn_const) N H hNC hHC hGN hGH j).2
  exact ⟨hBound, lintegral_preterminal_le fun t ht ↦ le_trans le_add_self (hBound t ht)⟩

set_option maxHeartbeats 1500000 in
/-- The Gram area kernel and the true material fields of a preterminal
smooth immersed MCF give finite Gaussian dissipation and vanishing
weighted defect on any fixed negative parabolic time window. The flow
needs closed-window spacetime properness only strictly before the pole. -/
public theorem exists_terminal_gaussian_dissipation_of_spacetime_proper_mcf [LocallyCompactSpace M]
    {I : Set ℝ} (hI : IsOpen I) {T : ℝ} (hT : 0 < T) (hWin : Ico 0 T ⊆ I)
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ j, (a j).source) = univ)
    (hChart : ∀ j, ContMDiffOn mod mod ∞ (a j).symm (a j).target)
    (ha : ∀ j l, ContDiffOn ℝ 1 ((a j).symm.trans (a l)) ((a j).symm.trans (a l)).source)
    (p : ℕ → Plane → M) (hp : ∀ j, Measurable (p j)) (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (F : ℝ × M → E) (hFM : Measurable F)
    (hTrack : ∀ t ∈ Ico 0 T, IsProperMap (fun q : Icc (0 : ℝ) t × M ↦ (q.1, F (q.1,q.2))))
    (hF : ∀ l, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) (I ×ˢ (a l).target))
    (hFrame : ∀ l z, z ∈ I ×ˢ (a l).target →
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (0,frame i)))
    (hFlow : ∀ l z, z ∈ Ico 0 T ×ˢ (a l).target →
      fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (1,0) =
        chartMeanCurvatureVector (fun w ↦ F (z.1,p l w)) frame z.2)
    (ν₀ : Measure M) (hν₀ : ∀ l, ν₀.restrict (a l).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (0,p l z)) (a l).target)).map (p l))
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, ν₀ {x | ‖F (0,x) - y‖ < q} ≤ ENNReal.ofReal (D * Real.pi * q ^ 2)) :
    ∃ (μ : Kernel ℝ M) (H N : ℝ × M → E), IsSFiniteKernel μ ∧ μ 0 = ν₀ ∧
      (∀ s ∈ I, ∀ l, (μ s).restrict (a l).source =
        (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p l z)) (a l).target)).map (p l)) ∧
      (∀ l s z, s ∈ Ico 0 T → z ∈ (a l).target →
        H (s,p l z) = chartMeanCurvatureVector (fun w ↦ F (s,p l w)) frame z ∧
        N (s,p l z) = (Submodule.span ℝ (range (fun i ↦ fderiv ℝ (fun w ↦ F (s,p l w)) z (frame i))))ᗮ.starProjection
          (F (s,p l z) - y)) ∧
      Measurable H ∧ Measurable N ∧ ContinuousOn H (I ×ˢ univ) ∧ ContinuousOn N (I ×ˢ univ) ∧
      (let W (s : ℝ) (x : M) := ENNReal.ofReal
         (gaussianDefectIntegrand T s (F (s,x) - y) (H (s,x)) (N (s,x)))
       (∀ t ∈ Ico 0 T,
         (∫⁻ x, ENNReal.ofReal (backwardGaussian 2 T (F (t,x) - y) t) ∂(μ t)) +
           (∫⁻ s in Ioc 0 t, ∫⁻ x, W s x ∂(μ s)) ≤ ENNReal.ofReal D) ∧
       (∫⁻ s in Ioo 0 T, ∫⁻ x, W s x ∂(μ s)) ≤ ENNReal.ofReal D ∧
       ∀ (a b : ℝ), b < 0 → ∀ scale : ℕ → ℝ, (∀ j, 0 < scale j) →
         Tendsto scale atTop (𝓝 0) →
         Tendsto (fun j ↦ ∫⁻ s in Ioc (T + (scale j)^2 * a) (T + (scale j)^2 * b),
           ∫⁻ x, W s x ∂(μ s)) atTop (𝓝 0)) := by
  classical
  obtain ⟨μ,hμFin,hμ,_⟩ := exists_material_gramArea_kernel_restrict_compactMass hI a hCover
    ha p hp hInv F (fun l ↦ (hF l).of_le (by norm_num))
  let : IsSFiniteKernel μ := hμFin
  have hμ₀ : μ 0 = ν₀ := by
    apply measure_eq_of_restrict_countable_cover_eq (fun l ↦ (a l).source)
      (fun l ↦ (a l).open_source.measurableSet)
    · rw [hCover, Measure.restrict_univ]
    · rw [hCover, Measure.restrict_univ]
    · exact fun l ↦ (hμ 0 (hWin ⟨le_rfl,hT⟩) l).trans (hν₀ l).symm
  have hFC := continuousOn_of_material_chart_representatives hI a hCover p hInv F
    (fun l ↦ (hF l).continuousOn)
  have hCov (x : M) : ∃ l, x ∈ (a l).source :=
    mem_iUnion.mp (show x ∈ ⋃ l, (a l).source from hCover ▸ mem_univ x)
  obtain ⟨N₀,H₀,hN₀,hH₀,hNChart,hHChart,_⟩ :=
    exists_materialNormalPosition_velocity hI a p hInv ha hCov F y hF hFrame
  let J := I ×ˢ (univ : Set M)
  let N := J.indicator N₀
  let H := J.indicator H₀
  have hN' : EqOn N N₀ J := fun z hz ↦ indicator_of_mem hz _
  have hH' : EqOn H H₀ J := fun z hz ↦ indicator_of_mem hz _
  have hJM : MeasurableSet J := (hI.prod isOpen_univ).measurableSet
  have hHM : Measurable H := by
    change Measurable (J.indicator H₀)
    rw [← piecewise_eq_indicator]
    exact hH₀.measurable_piecewise continuousOn_const hJM
  have hNM : Measurable N := by
    change Measurable (J.indicator N₀)
    rw [← piecewise_eq_indicator]
    exact hN₀.measurable_piecewise continuousOn_const hJM
  have hHC := hH₀.congr hH'
  have hNC := hN₀.congr hN'
  have hHN (l : ℕ) (s : ℝ) (hs : s ∈ I) (z : Plane) (hz : z ∈ (a l).target) :
      H (s,p l z) = fderiv ℝ (fun w : ℝ × Plane ↦ F (w.1,p l w.2)) (s,z) (1,0) ∧
      N (s,p l z) = (Submodule.span ℝ (range (fun i ↦ fderiv ℝ (fun w ↦ F (s,p l w)) z (frame i))))ᗮ.starProjection
        (F (s,p l z) - y) :=
    ⟨(hH' ⟨hs,mem_univ _⟩).trans (hHChart l s hs z hz),
      (hN' ⟨hs,mem_univ _⟩).trans (hNChart l s hs z hz)⟩
  have hInitial' (q : ℝ) (hq : 0 < q) :
      μ 0 {x | ‖F (0,x) - y‖ < q} ≤ ENNReal.ofReal (D * Real.pi * q ^ 2) := by
    rw [hμ₀]
    exact hInitial q hq
  obtain ⟨hMass,hFin⟩ := gaussian_mass_add_dissipation_before_terminal_of_spacetime_proper_mcf
    hI hWin μ F hTrack a hCover hChart ha p hp hInv hF hFrame hFlow hμ hFC hFM y hD hInitial'
    H N hHC hNC hHM hNM (fun l s hs z hz ↦ (hHN l s hs z hz).1)
    (fun l s hs z hz ↦ (hHN l s hs z hz).2)
  refine ⟨μ,H,N,hμFin,hμ₀,hμ,?_,hHM,hNM,hHC,hNC,hMass,hFin,?_⟩
  · intro l s z hs hz
    obtain ⟨hHz,hNz⟩ := hHN l s (hWin hs) z hz
    exact ⟨hHz.trans (hFlow l (s,z) ⟨hs,hz⟩),hNz⟩
  · intro a' b hb scale hscale hzero
    have hW : Measurable (fun z : ℝ × M ↦ ENNReal.ofReal
        (gaussianDefectIntegrand T z.1 (F z - y) (H z) (N z))) := by
      unfold gaussianDefectIntegrand
      exact ((measurable_backwardGaussian_two T (hFM.sub_const y)).mul (by fun_prop)).ennreal_ofReal
    exact tendsto_setLIntegral_parabolic_preterminal_window hT hb
      hW.lintegral_kernel_prod_right' (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hFin) scale hscale hzero

end LeanGeometry.Ilmanen1995
