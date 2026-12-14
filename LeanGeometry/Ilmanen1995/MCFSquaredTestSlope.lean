module

public import LeanGeometry.Ilmanen1995.BrakkeTestSlope
public import LeanGeometry.Ilmanen1995.GramAreaTime
public import LeanGeometry.Ilmanen1995.ProperGaussianCurvature
public import LeanGeometry.Ilmanen1995.RescaledTestSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Proper immersed mean-curvature flows satisfy the localized area slope bound -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Huisken1990 MeasureTheory ProbabilityTheory Set
open scoped BigOperators CompactlySupported ContDiff ENNReal InnerProductSpace
  Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "Model" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold Model ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The squared ambient cutoff has its actual global first-variation
derivative on a proper material window and is continuous through both
endpoints. One partition covers the tube of its ambient support. The
formula uses material mean curvature even at self-intersections. -/
public theorem time_regular_squaredCutoff_gramArea_of_spacetime_proper_mcf
    {I : Set ℝ} (hI : IsOpen I) {u v : ℝ} (huv : u ≤ v) (hJ : Icc u v ⊆ I)
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ j, (a j).source) = univ)
    (hChart : ∀ j, ContMDiffOn Model Model ∞ (a j).symm (a j).target)
    (p : ℕ → Plane → M) (hp : ∀ j, Measurable (p j))
    (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (F H : ℝ × M → E)
    (hTrack : IsProperMap (fun q : Icc u v × M ↦ (q.1, F (q.1, q.2))))
    (hF : ∀ j, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1, p j z.2)) (I ×ˢ (a j).target))
    (hFrame : ∀ j z, z ∈ I ×ˢ (a j).target →
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun w : ℝ × Plane ↦ F (w.1,p j w.2)) z
        (0,frame i)))
    (hFlow : ∀ j z, z ∈ Icc u v ×ˢ (a j).target →
      fderiv ℝ (fun w : ℝ × Plane ↦ F (w.1,p j w.2)) z (1,0) =
        chartMeanCurvatureVector (fun w ↦ F (z.1,p j w)) frame z.2)
    (hH : ContinuousOn H (I ×ˢ (univ : Set M)))
    (hHChart : ∀ j s, s ∈ Icc u v → ∀ z ∈ (a j).target,
      H (s,p j z) = chartMeanCurvatureVector (fun w ↦ F (s,p j w)) frame z)
    (μ : ℝ → Measure M)
    (hμ : ∀ s ∈ I, ∀ j, (μ s).restrict (a j).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p j z)) (a j).target)).map (p j))
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψComp : HasCompactSupport ψ) :
    let w (s : ℝ) (x : M) := ψ (F (s,x)) ^ 2
    let d (s : ℝ) (x : M) := -w s x * ‖H (s,x)‖ ^ 2 +
      ⟪(2 * ψ (F (s,x))) • gradient ψ (F (s,x)), H (s,x)⟫_ℝ
    ContinuousOn (fun s ↦ ∫ x, w s x ∂(μ s)) (Icc u v) ∧
      (∀ s ∈ Icc u v, Integrable (d s) (μ s)) ∧
      ∀ s ∈ Ioo u v, HasDerivAt (fun t ↦ ∫ x, w t x ∂(μ t))
        (∫ x, d s x ∂(μ s)) s := by
  intro w d
  classical
  let f (l : ℕ) (z : ℝ × Plane) := F (z.1, p l z.2)
  have hFcont := continuousOn_of_material_chart_representatives hI a hCover p hInv F
    (fun l ↦ (hF l).continuousOn)
  obtain ⟨n,j,χ,U,_,hTube,hSum,hχ⟩ := exists_material_cutoff_partition_of_spacetime_proper
    (F := fun (s : Icc u v) x ↦ F (s,x)) hTrack isCompact_univ hψComp a hCover hChart
  let C (i : Fin n) := materialChartCutoff (a (j i)) (χ i)
  have hCc (i : Fin n) : HasCompactSupport (C i) :=
    hasCompactSupport_materialChartCutoff (a (j i)) (χ i) (hχ i).2.1 (hχ i).2.2.1
  have hCU (i : Fin n) : tsupport (C i) ⊆ (a (j i)).target := by
    obtain ⟨_, h1, h2⟩ :=
      materialChartCutoff_support (a (j i)) (χ i) (hχ i).2.1 (hχ i).2.2.1
    exact h1.trans h2
  have hC (i : Fin n) : Continuous (C i) := (hχ i).2.2.2.2.continuous
  have hCEq (i : Fin n) : EqOn (C i) (χ i ∘ p (j i)) (a (j i)).target := by
    intro z hz
    rw [show C i z = χ i ((a (j i)).symm z) from materialChartCutoff_apply_of_mem_target _ _ hz]
    exact congrArg (χ i) ((hInv (j i) hz).symm)
  have hOne (s : ℝ) (hs : s ∈ Icc u v) (x : M) (hx : ψ (F (s,x)) ≠ 0) : ∑ i, χ i x = 1 :=
    hSum x (hTube ⟨s,hs⟩ (mem_univ _) x (subset_tsupport ψ hx))
  have hχm (i : Fin n) : Measurable (χ i) := (hχ i).2.2.2.1.continuous.measurable
  have hχs (i : Fin n) : support (χ i) ⊆ (a (j i)).source :=
    (subset_tsupport _).trans (hχ i).2.2.1
  have hw (s : ℝ) (hs : s ∈ Icc u v) : ∀ x ∈ support (w s), ∑ i, χ i x = 1 :=
    fun x hx ↦ hOne s hs x (fun hz ↦ hx (by simp [w,hz]))
  have hd (s : ℝ) (hs : s ∈ Icc u v) : ∀ x ∈ support (d s), ∑ i, χ i x = 1 :=
    fun x hx ↦ hOne s hs x (fun hz ↦ hx (by simp [d,w,hz]))
  have hwCont : ContinuousOn (fun z : ℝ × M ↦ ψ (F z) ^ 2) (I ×ˢ (univ : Set M)) :=
    (hψ.continuous.comp_continuousOn hFcont).pow 2
  have hGrad : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hψ.continuous_fderiv one_ne_zero)
  have hdCont : ContinuousOn (fun z : ℝ × M ↦ d z.1 z.2) (I ×ˢ (univ : Set M)) := by
    have hValue := hψ.continuous.comp_continuousOn hFcont
    have hTwo : ContinuousOn (fun _ : ℝ × M ↦ (2 : ℝ)) (I ×ˢ (univ : Set M)) :=
      continuousOn_const
    have hV := (hTwo.mul hValue).smul (hGrad.comp_continuousOn hFcont)
    exact (hwCont.neg.mul (hH.norm.pow 2)).add (hV.inner hH)
  have hSlice (s : ℝ) (hs : s ∈ Icc u v) (l : ℕ) :
      ContDiffOn ℝ 1 ((fun x ↦ F (s,x)) ∘ p l) (a l).target :=
    ((hF l).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz ↦ ⟨hJ hs,hz⟩)
  let J (l : ℕ) (s : ℝ) (z : Plane) := Real.sqrt (chartMetric (f l) frame (s,z)).det
  have hJCont (l : ℕ) (s : ℝ) (hs : s ∈ Icc u v) : ContinuousOn (J l s) (a l).target :=
    ((contDiffOn_vector_chart_area_density frame (hI.prod (a l).open_target)
      (hF l) (hFrame l)).continuousOn).comp
        ((continuous_const.prodMk continuous_id).continuousOn) (fun _ hz ↦ ⟨hJ hs,hz⟩)
  have hArea (l : ℕ) (s : ℝ) (hs : s ∈ Icc u v) (z : Plane) (hz : z ∈ (a l).target) :
      surfaceDensity (fun y ↦ F (s,p l y)) frame z = J l s z := by
    have hAt : DifferentiableAt ℝ (f l) (s,z) :=
      ((hF l).differentiableOn (by norm_num)).differentiableAt
        ((hI.prod (a l).open_target).mem_nhds ⟨hJ hs,hz⟩)
    exact (chartArea_eq_surfaceDensity_spatial_slice frame hAt).symm
  have hIntegrate (s : ℝ) (hs : s ∈ Icc u v) (g : M → ℝ) (hg : Continuous g)
      (hgOne : ∀ x ∈ support g, ∑ i, χ i x = 1) :
      Integrable g (μ s) ∧
        (∫ x, g x ∂(μ s)) = ∑ i, ∫ z, C i z * (g (p (j i) z) * J (j i) s z) := by
    let q (i : Fin n) (z : Plane) := C i z * (g (p (j i) z) * J (j i) s z)
    have hInt (i : Fin n) : Integrable (q i) volume := by
      have hp' : ContinuousOn (p (j i)) (a (j i)).target :=
        (a (j i)).symm.continuousOn.congr (hInv (j i))
      have hQC : Continuous (q i) := by
        apply continuous_iff_continuousAt.mpr
        intro z
        by_cases hz : z ∈ (a (j i)).target
        · have hQC' : ContinuousOn (q i) (a (j i)).target :=
            (hC i).continuousOn.mul ((hg.comp_continuousOn hp').mul (hJCont (j i) s hs))
          exact hQC'.continuousAt ((a (j i)).open_target.mem_nhds hz)
        · have hOutside : ∀ᶠ y in 𝓝 z, y ∉ tsupport (C i) :=
            (isClosed_tsupport (C i)).isOpen_compl.eventually_mem (fun h ↦ hz (hCU i h))
          have hzero : ContinuousAt (fun _ : Plane ↦ (0 : ℝ)) z := continuousAt_const
          apply hzero.congr_of_eventuallyEq
          filter_upwards [hOutside] with y hy
          have hy0 : C i y = 0 := notMem_support.mp (fun h ↦ hy (subset_tsupport _ h))
          simp only [q, hy0, zero_mul]
      exact hQC.integrable_of_hasCompactSupport (hCc i).mul_right
    have hEq (i : Fin n) :
        (a (j i)).target.indicator (fun z ↦ χ i (p (j i) z) *
          (g (p (j i) z) * surfaceDensity (fun y ↦ F (s,p (j i) y)) frame z)) = q i := by
      funext z
      by_cases hz : z ∈ (a (j i)).target
      · simp only [indicator_of_mem hz, hArea (j i) s hs z hz, q, hCEq i hz, Function.comp_apply]
      · simp only [indicator_of_notMem hz, q,
          show C i z = 0 from materialChartCutoff_apply_of_notMem_target _ _ hz, zero_mul]
    obtain ⟨hi, he⟩ := integral_gramArea_eq_sum_partition (μ s) a p hp (fun x ↦ F (s,x))
      (hSlice s hs) (hμ s (hJ hs)) j χ hχm hχs g hg.measurable hgOne
      (fun i ↦ (hEq i).symm ▸ hInt i)
    exact ⟨hi, he.trans (Finset.sum_congr rfl fun i _ ↦
      congrArg (fun k : Plane → ℝ ↦ ∫ z, k z) (hEq i))⟩
  have hwSum (s : ℝ) (hs : s ∈ Icc u v) := hIntegrate s hs (w s)
    (continuousOn_univ.mp (hwCont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ ↦ ⟨hJ hs,mem_univ _⟩))) (hw s hs)
  have hdSum (s : ℝ) (hs : s ∈ Icc u v) := hIntegrate s hs (d s)
    (continuousOn_univ.mp (hdCont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ ↦ ⟨hJ hs,mem_univ _⟩))) (hd s hs)
  have hTime := time_regular_integral_gramArea_of_compact_partition hI huv hJ μ F a p hp hInv
    hF hFrame hμ j χ C hχm hχs hC hCc hCU hCEq (fun z ↦ w z.1 z.2) hwCont hw
  refine ⟨hTime.2.1, fun s hs ↦ (hdSum s hs).1, ?_⟩
  intro s hs
  have hsJ : s ∈ Icc u v := Ioo_subset_Icc_self hs
  have hsub : Ioo u v ⊆ I := Ioo_subset_Icc_self.trans hJ
  have hLocal (i : Fin n) :
      HasDerivAt (fun t ↦ ∫ z, C i z * (w t (p (j i) z) * J (j i) t z))
        (∫ z, C i z * (d s (p (j i) z) * J (j i) s z)) s := by
    let : (volume : Measure Plane).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    have h := hasDerivAt_integral_squaredCutoff_chartArea (F := f (j i))
      (χ := C i) (ψ := ψ) (volume : Measure Plane) frame isOpen_Ioo (a (j i)).open_target hs
      ((hF (j i)).mono (prod_mono hsub Subset.rfl))
      (fun z hz ↦ hFrame _ z ⟨hsub hz.1,hz.2⟩)
      (fun z hz ↦ hFlow _ z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩) hψ (hC i) (hCc i) (hCU i)
    refine h.congr_deriv (integral_congr_ae (ae_of_all _ fun z ↦ ?_))
    by_cases hz : z ∈ (a (j i)).target
    · simp only [w,d,J,f,hHChart (j i) s hsJ z hz]
    · simp only [show C i z = 0 from materialChartCutoff_apply_of_notMem_target _ _ hz, zero_mul]
  have hSumDeriv := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hLocal i)
  have hSumDeriv' := hSumDeriv.congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem hs).mono fun t ht ↦ (hwSum t (Ioo_subset_Icc_self ht)).2)
  exact hSumDeriv'.congr_deriv (hdSum s hsJ).2.symm


set_option maxHeartbeats 2000000 in
/-- A spacetime-proper vector mean-curvature flow has a subsequential weak
area blowup at its positive terminal time. The approximating measures
are the ambient pushforwards of its actual material Gram measures.
The initial area ratios give the later area ratios, and the flow law
gives the localized physical test slope; neither is a separate hypothesis.
The conclusion is weak area-measure convergence on the entire negative
half-line. -/
public theorem exists_weakAreaBlowupAt_and_area_ratio_of_spacetime_proper_mcf
    [LocallyCompactSpace M] [SecondCountableTopology E]
    {I : Set ℝ} (hI : IsOpen I) {T : ℝ} (hT : 0 < T) (hWin : Ico 0 T ⊆ I)
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ j, (a j).source) = univ)
    (hChart : ∀ j, ContMDiffOn Model Model ∞ (a j).symm (a j).target)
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
    ∃ μ : Kernel ℝ M, IsSFiniteKernel μ ∧ μ 0 = ν₀ ∧
      (∀ s ∈ I, ∀ l, (μ s).restrict (a l).source =
        (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p l z)) (a l).target)).map (p l)) ∧
      (∀ t ∈ Ico 0 T, ∀ x : E, ∀ r > 0,
        ((μ t).map (fun z ↦ F (t,z))) (Metric.ball x r) ≤
          ENNReal.ofReal (gaussianBallGrowthConstant * D * r ^ 2)) ∧
      (let m (t : ℝ) : Measure E := (μ t).map (fun x ↦ F (t,x))
       ∃ (ν : ℝ → Measure E) (φ : ℕ → ℕ), StrictMono φ ∧ IsWeakAreaBlowupAt (Ico 0 T) m y T ν ∧
        ∀ t < 0, VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (scales (φ j)) m t)
          atTop (ν t) ∧
          ∀ (x : E) (r : ℝ), 0 < r →
            ν t (Metric.ball x r) ≤ ENNReal.ofReal (gaussianBallGrowthConstant * D * r ^ 2)) := by
  have ha₁ : ∀ j l, ContDiffOn ℝ 1 ((a j).symm.trans (a l)) ((a j).symm.trans (a l)).source :=
    fun j l ↦ (ha j l).of_le (by norm_num)
  have hF₁ : ∀ l, ContDiffOn ℝ 1 (fun z : ℝ × Plane ↦ F (z.1,p l z.2))
      (I ×ˢ (a l).target) := fun l ↦ (hF l).of_le (by norm_num)
  obtain ⟨μ,hμFin,hμ⟩ := exists_material_gramArea_kernel_restrict hI a ha₁ p hp hInv F hF₁
  have hUnique (t : ℝ) (ht : t ∈ I) (ρ : Measure M)
      (hρ : ∀ l, ρ.restrict (a l).source =
        (volume.withDensity (coareaAreaDensity (fun z ↦ F (t,p l z)) (a l).target)).map (p l)) :
      μ t = ρ := by
    apply measure_eq_of_restrict_countable_cover_eq (fun l ↦ (a l).source)
      (fun l ↦ (a l).open_source.measurableSet)
    · rw [hCover, Measure.restrict_univ]
    · rw [hCover, Measure.restrict_univ]
    · exact fun l ↦ (hμ t ht l).trans (hρ l).symm
  have hμ₀ : μ 0 = ν₀ := hUnique 0 (hWin ⟨le_rfl, hT⟩) ν₀ hν₀
  have hBefore {c : ℝ} (hc : c < T) : Icc 0 c ⊆ Ico 0 T :=
    fun t ht ↦ ⟨ht.1, ht.2.trans_lt hc⟩
  have hGaussian (c : ℝ) (hc : c ∈ Ioo 0 T) (x : E) :
      ∃ H : ℝ × M → E, ContinuousOn H (I ×ˢ (univ : Set M)) ∧
        (∀ l s, s ∈ Icc 0 c → ∀ z ∈ (a l).target,
          H (s,p l z) = chartMeanCurvatureVector (fun w ↦ F (s,p l w)) frame z) ∧
        ∀ t ∈ Icc 0 c, ∀ R > 0, μ t {p | ‖F (t,p) - x‖ < R} ≤
          ENNReal.ofReal (gaussianBallGrowthConstant * D * R ^ 2) := by
    let r := Real.sqrt c
    have hr : 0 < r := Real.sqrt_pos.2 hc.1
    have hSq : r ^ 2 = c := Real.sq_sqrt hc.1.le
    have hTime : 0 ≤ c - r ^ 2 := by rw [hSq,sub_self]
    have hWindow : Icc (c-r^2) c = Icc 0 c := by rw [hSq,sub_self]
    have hInc := hBefore hc.2
    obtain ⟨ρ,_,H,_,_,_,hρ,_,hHN,hReg,hG⟩ :=
      exists_gaussian_curvature_cylinder_with_regular_fields hI hr hTime (hInc.trans hWin)
        a hCover hChart ha p hp hInv F hFM (fun b hb ↦ hTrack b (hInc hb))
        hF hFrame (fun l z hz ↦ hFlow l z ⟨hInc hz.1,hz.2⟩) ν₀ hν₀ x hD (hInitial x)
    refine ⟨H,hReg.2.1,fun l s hs z hz ↦ (hHN l s z hs hz).1,?_⟩
    intro t ht R hR
    have htI := hWin (hInc ht)
    rw [hUnique t htI (ρ t) (hρ t htI)]
    exact hG.2.1 t (hWindow.symm ▸ ht) R hR
  let m (t : ℝ) : Measure E := (μ t).map (fun x ↦ F (t,x))
  let D' := 4 * Real.exp (1/4) * D
  have hD' : 0 ≤ D' := by dsimp [D']; positivity
  have hFactor (r : ℝ) : D' * Real.pi * r ^ 2 = gaussianBallGrowthConstant * D * r ^ 2 := by
    unfold D' gaussianBallGrowthConstant
    ring
  have hFm (t : ℝ) : Measurable (fun x ↦ F (t,x)) :=
    hFM.comp (measurable_const.prodMk measurable_id)
  have hArea (t : ℝ) (ht : t ∈ Ico 0 T) (x : E) (R : ℝ) (hR : 0 < R) :
      m t (Metric.ball x R) ≤ ENNReal.ofReal (D' * Real.pi * R ^ 2) := by
    let c := (t+T)/2
    have hc : c ∈ Ioo 0 T := ⟨by dsimp [c]; linarith [ht.1], by dsimp [c]; linarith [ht.2]⟩
    obtain ⟨_,_,_,hG⟩ := hGaussian c hc x
    have ht' : t ∈ Icc 0 c := ⟨ht.1,by dsimp [c]; linarith [ht.2]⟩
    change (μ t).map (fun p ↦ F (t,p)) (Metric.ball x R) ≤ _
    rw [Measure.map_apply (hFm t) Metric.isOpen_ball.measurableSet, hFactor]
    change μ t {p | dist (F (t,p)) x < R} ≤ _
    simpa only [dist_eq_norm] using hG t ht' R hR
  have hSlope (χ : C_c(E, ℝ)) (hχ : ContDiff ℝ 2 χ)
      (K : Set E) (hK : MeasurableSet K) (hSupport : support χ ⊆ K)
      (A B : ℝ≥0) (a₀ b₀ : ℝ) (ha₀ : a₀ ∈ Ico 0 T) (hb₀ : b₀ ∈ Ico 0 T) (hab : a₀ ≤ b₀)
      (hGrad : ∀ x ∈ K, ‖gradient χ x‖ ^ 2 ≤ A)
      (hMass : ∀ t ∈ Ioo a₀ b₀, m t K ≤ B) :
      (∫ x, χ x ^ 2 ∂(m b₀)) - (∫ x, χ x ^ 2 ∂(m a₀)) ≤ (A : ℝ) * B * (b₀ - a₀) := by
    let c := (b₀+T)/2
    have hc : c ∈ Ioo 0 T := ⟨by dsimp [c]; linarith [hb₀.1], by dsimp [c]; linarith [hb₀.2]⟩
    have hInc := hBefore hc.2
    obtain ⟨H,hH,hHChart,_⟩ := hGaussian c hc y
    obtain ⟨hcE,hInt,hDeriv⟩ :=
      time_regular_squaredCutoff_gramArea_of_spacetime_proper_mcf hI hc.1.le (hInc.trans hWin)
        a hCover hChart p hp hInv F H (hTrack c ⟨hc.1.le,hc.2⟩) hF hFrame
        (fun l z hz ↦ hFlow l z ⟨hInc hz.1,hz.2⟩) hH hHChart (fun s ↦ μ s)
        hμ (hχ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)) χ.hasCompactSupport
    have hb₀c : b₀ ≤ c := by dsimp [c]; linarith [hb₀.2]
    have hcc : Icc a₀ b₀ ⊆ Icc 0 c := Icc_subset_Icc ha₀.1 hb₀c
    have hoo : Ioo a₀ b₀ ⊆ Ioo 0 c := Ioo_subset_Ioo ha₀.1 hb₀c
    have hMassMat (t : ℝ) (ht : t ∈ Ioo a₀ b₀) : μ t ((fun x ↦ F (t,x)) ⁻¹' K) ≤ B := by
      rw [← Measure.map_apply (hFm t) hK]
      exact hMass t ht
    have hMat := upperSlope_squaredCutoff_of_hasDerivAt (fun s ↦ μ s) (fun s x ↦ F (s,x))
      (fun s x ↦ H (s,x)) χ hK hSupport hGrad hab (fun t _ ↦ hFm t) hMassMat (hcE.mono hcc)
      (fun t ht ↦ hInt t (hcc (Ioo_subset_Icc_self ht))) (fun t ht ↦ hDeriv t (hoo ht))
    have hTest (t : ℝ) : (∫ x, χ x ^ 2 ∂(m t)) = ∫ x, χ (F (t,x)) ^ 2 ∂(μ t) :=
      integral_map (hFm t).aemeasurable (χ.continuous.pow 2).aestronglyMeasurable
    simpa only [hTest] using hMat
  have hNear : Ioo (T - T) T ⊆ Ico 0 T := by
    rw [sub_self]
    exact fun t ht ↦ ⟨ht.1.le,ht.2⟩
  refine ⟨μ,hμFin,hμ₀,hμ,?_,?_⟩
  · simpa only [m,hFactor] using hArea
  simpa only [m,hFactor] using
    exists_weakAreaBlowupAt_of_localized_area_slope ordConnected_Ico m y hT hNear
      hD' hArea hSlope scales hpos hzero

/-- The preterminal spacetime-proper extraction expressed only in terms
of the chosen scale subsequence and its weak area slices. -/
public theorem exists_weakAreaBlowupAt_of_spacetime_proper_mcf
    [LocallyCompactSpace M] [SecondCountableTopology E]
    {I : Set ℝ} (hI : IsOpen I) {T : ℝ} (hT : 0 < T) (hWin : Ico 0 T ⊆ I)
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ j, (a j).source) = univ)
    (hChart : ∀ j, ContMDiffOn Model Model ∞ (a j).symm (a j).target)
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
    ∃ μ : Kernel ℝ M, IsSFiniteKernel μ ∧ μ 0 = ν₀ ∧
      (∀ s ∈ I, ∀ l, (μ s).restrict (a l).source =
        (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p l z)) (a l).target)).map (p l)) ∧
      (let m (t : ℝ) : Measure E := (μ t).map (fun x ↦ F (t,x))
       ∃ (ν : ℝ → Measure E) (φ : ℕ → ℕ), StrictMono φ ∧ IsWeakAreaBlowupAt (Ico 0 T) m y T ν ∧
        ∀ t < 0, VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (scales (φ j)) m t)
          atTop (ν t) ∧
          ∀ (x : E) (r : ℝ), 0 < r →
            ν t (Metric.ball x r) ≤ ENNReal.ofReal (gaussianBallGrowthConstant * D * r ^ 2)) := by
  obtain ⟨μ,hμFin,hμ₀,hμ,_,hBlowup⟩ := exists_weakAreaBlowupAt_and_area_ratio_of_spacetime_proper_mcf
    hI hT hWin a hCover hChart ha p hp hInv F hFM hTrack hF hFrame hFlow
    ν₀ hν₀ hD hInitial y scales hpos hzero
  exact ⟨μ,hμFin,hμ₀,hμ,hBlowup⟩

end LeanGeometry.Ilmanen1995
