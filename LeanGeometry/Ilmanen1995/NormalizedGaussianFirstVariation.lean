module

public import LeanGeometry.Ilmanen1995.FixedGaussianChartVariation
public import LeanGeometry.Ilmanen1995.GramAreaTime
public import LeanGeometry.Ilmanen1995.MaterialVarifoldFirstVariation
import LeanGeometry.Ilmanen1995.ProperGaussianCurvature
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # Global fixed-Gaussian first variation for normalized material flow -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Huisken1990 MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "Model" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)
local notation "tangentSpan" => fun (f : Plane → _) z ↦
  Submodule.span ℝ (range (fun i ↦ fderiv ℝ f z (frame i)))
local notation "rho" => fun x ↦ backwardGaussian 2 0 x (-1)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold Model ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

private theorem integral_fixedGaussian_raw_eq_normalDefect
    (a : ℕ → OpenPartialHomeomorph M Plane) (p : ℕ → Plane → M)
    (hCover : ∀ x, ∃ i, x ∈ (a i).source) (F H K : M → E) (hProper : IsProperMap F)
    (hChart : ∀ i, ContMDiffOn Model Model ∞ (a i).symm (a i).target)
    (hp : ∀ i, Measurable (p i)) (hInv : ∀ i, EqOn (p i) (a i).symm (a i).target)
    (ha : ∀ i j, ContDiffOn ℝ 2 ((a i).symm.trans (a j)) ((a i).symm.trans (a j)).source)
    (hF : ∀ i, ContDiffOn ℝ 2 (F ∘ p i) (a i).target)
    (hFrame : ∀ i z, z ∈ (a i).target →
      LinearIndependent ℝ (fun j ↦ fderiv ℝ (F ∘ p i) z (frame j)))
    (hH : ∀ i z, z ∈ (a i).target → H (p i z) = chartMeanCurvatureVector (F ∘ p i) frame z)
    (hK : ∀ i z, z ∈ (a i).target → K (p i z) = (tangentSpan (F ∘ p i) z)ᗮ.starProjection (F (p i z)))
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ i, μ.restrict (a i).source =
      (volume.withDensity (coareaAreaDensity (F ∘ p i) (a i).target)).map (p i))
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψComp : HasCompactSupport ψ) :
    let B (x : E) := rho x * ψ x
    let Z (x : M) := H x + (1/2 : ℝ) • K x
    let d (x : M) := rho (F x) * (⟪gradient ψ (F x),Z x⟫_ℝ - ψ (F x) * ‖Z x‖ ^ 2)
    Integrable d μ →
    (∫ x, (fderiv ℝ B (F x) (H x + (1/2 : ℝ) • F x) + B (F x) * (1 - ‖H x‖ ^ 2)) ∂μ) =
      ∫ x, d x ∂μ := by
  intro B Z d hd
  let Y (x : E) := (B x / 2) • x
  have hB : ContDiff ℝ 1 B := (contDiff_fixedGaussian 1).mul hψ
  have hY : ContDiff ℝ 1 Y := by
    simp only [Y, div_eq_mul_inv]
    exact (hB.mul contDiff_const).smul contDiff_id
  have hYSupp : HasCompactSupport Y := hψComp.of_isClosed_subset (isClosed_tsupport _) <|
    closure_mono fun x hx ↦ show x ∈ support ψ from by
      by_contra hn
      exact hx (by simp only [Y, B, notMem_support.mp hn, mul_zero, zero_div, zero_smul])
  let P := materialSurfacePlane a p hCover F hFrame
  let graph (x : M) := (F x, P x)
  let D (x : M) := surfaceVarifoldDivergence Y (graph x)
  let C (x : M) := ⟪H x,Y (F x)⟫_ℝ
  have ha₁ i j := (ha i j).of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have hSlice := firstVariation_immersedMaterialSurfaceVarifold a p hCover F hProper hChart hp hInv
    ha hF hFrame μ hμ Y hY hYSupp
  have hG : Continuous graph :=
    hProper.continuous.prodMk (continuous_materialSurfacePlane a p hCover F hFrame hInv ha₁ hF)
  have hHm : materialMeanCurvature a p hCover F = H := by
    funext x
    obtain ⟨i, hi⟩ := hCover x
    have hz := (a i).map_source hi
    have hx : p i (a i x) = x := (hInv i hz).trans ((a i).left_inv hi)
    rw [materialMeanCurvature_eq_chart a p hCover F hInv ha hF hFrame hi]
    simpa only [hx] using (hH i (a i x) hz).symm
  have hDI : Integrable D μ :=
    (integrable_map_measure (continuous_surfaceVarifoldDivergence hY).aestronglyMeasurable
      hG.measurable.aemeasurable).mp hSlice.1
  have hCI : Integrable C μ := by simpa only [C, hHm] using hSlice.2.1
  have hDC : (∫ x,D x ∂μ) = -(∫ x,C x ∂μ) := by
    have hh := integral_map (μ := μ) hG.measurable.aemeasurable
      (continuous_surfaceVarifoldDivergence hY).aestronglyMeasurable
    have hEq := hSlice.2.2
    change (∫ q, surfaceVarifoldDivergence Y q ∂μ.map graph) = _ at hEq
    rw [hh, hHm] at hEq
    exact hEq
  calc
    _ = ∫ x, (D x + C x + d x) ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      obtain ⟨i, hi⟩ := hCover x
      let z := a i x
      let f := F ∘ p i
      have hz : z ∈ (a i).target := (a i).map_source hi
      have hx : p i z = x := (hInv i hz).trans ((a i).left_inv hi)
      let L := tangentSpan f z
      have hdim : Module.finrank ℝ L = 2 := by
        simpa only [L, Fintype.card_fin] using finrank_span_eq_card (hFrame i z hz)
      let b := (stdOrthonormalBasis ℝ L).reindex (finCongr hdim)
      have hp' : P x = SurfacePlane.ofSubmodule L hdim :=
        materialSurfacePlane_eq_chart a p hCover F hFrame hInv ha₁ hF hi
      have hDx : D x = frameTangentialDivergence (fun i ↦ (b i : E)) Y (F x) := by
        change surfaceVarifoldDivergence Y (F x, P x) = _
        rw [hp']
        exact surfaceVarifoldDivergence_ofSubmodule_eq_frame Y (F x) L hdim b
      have hHx : H x ∈ Lᗮ := by
        rw [← hx, hH i z hz]
        exact Submodule.starProjection_apply_mem Lᗮ _
      have hKx : K x = Lᗮ.starProjection (F x) := by
        rw [← hx, hK i z hz]
      rw [hDx]
      simpa only [C, d, Z, hKx, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using
        fixedGaussian_normalized_variation_identity L b (F x) (H x) hHx (hψ.differentiable_one _)
    _ = ∫ x, d x ∂μ := by
      change (∫ x, (D + C) x + d x ∂μ) = _
      rw [integral_add (hDI.add hCI) hd]
      change (∫ x, D x + C x ∂μ) + _ = _
      rw [integral_add hDI hCI, hDC, neg_add_cancel, zero_add]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem fderiv_material_spatial_slice {F : ℝ × Plane → E} {t : ℝ} {x : Plane}
    (hF : DifferentiableAt ℝ F (t,x)) (w : Plane) :
    fderiv ℝ (fun z ↦ F (t,z)) x w = fderiv ℝ F (t,x) (0,w) := by
  change fderiv ℝ (F ∘ Prod.mk t) x w = _
  rw [(hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv]
  rfl

set_option maxHeartbeats 600000 in
/-- Global fixed-Gaussian test variation on a compact time window of
spacetime-proper normalized material mean-curvature flow. -/
public theorem time_regular_fixedGaussian_gramArea_of_normalized_mcf
    {I : Set ℝ} (hI : IsOpen I) {u v : ℝ} (huv : u ≤ v) (hJ : Icc u v ⊆ I)
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ j, (a j).source) = univ)
    (hChart : ∀ j, ContMDiffOn Model Model ∞ (a j).symm (a j).target)
    (p : ℕ → Plane → M) (hp : ∀ j, Measurable (p j))
    (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (ha : ∀ j l, ContDiffOn ℝ 2 ((a j).symm.trans (a l)) ((a j).symm.trans (a l)).source)
    (F H K : ℝ × M → E)
    (hTrack : IsProperMap (fun q : Icc u v × M ↦ (q.1, F (q.1, q.2))))
    (hF : ∀ j, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1, p j z.2)) (I ×ˢ (a j).target))
    (hFrame : ∀ j z, z ∈ I ×ˢ (a j).target →
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun w : ℝ × Plane ↦ F (w.1,p j w.2)) z
        (0,frame i)))
    (hFlow : ∀ j z, z ∈ Icc u v ×ˢ (a j).target →
      fderiv ℝ (fun w : ℝ × Plane ↦ F (w.1,p j w.2)) z (1,0) =
        chartMeanCurvatureVector (fun w ↦ F (z.1,p j w)) frame z.2 + (1/2 : ℝ) • F (z.1,p j z.2))
    (hH : ContinuousOn H (I ×ˢ (univ : Set M)))
    (hHChart : ∀ j s, s ∈ Icc u v → ∀ z ∈ (a j).target,
      H (s,p j z) = chartMeanCurvatureVector (fun w ↦ F (s,p j w)) frame z)
    (hK : ContinuousOn K (I ×ˢ (univ : Set M)))
    (hKChart : ∀ j s, s ∈ Icc u v → ∀ z ∈ (a j).target,
      K (s,p j z) = (tangentSpan (fun w ↦ F (s,p j w)) z)ᗮ.starProjection (F (s,p j z)))
    (μ : ℝ → Measure M) (hFin : ∀ s ∈ Icc u v, IsFiniteMeasureOnCompacts (μ s))
    (hμ : ∀ s ∈ I, ∀ j, (μ s).restrict (a j).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p j z)) (a j).target)).map (p j))
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψComp : HasCompactSupport ψ) :
    let Z (s : ℝ) (x : M) := H (s,x) + (1/2 : ℝ) • K (s,x)
    let w (s : ℝ) (x : M) := rho (F (s,x)) * ψ (F (s,x))
    let d (s : ℝ) (x : M) := rho (F (s,x)) *
      (⟪gradient ψ (F (s,x)), Z s x⟫_ℝ - ψ (F (s,x)) * ‖Z s x‖ ^ 2)
    ContinuousOn (fun s ↦ ∫ x, w s x ∂(μ s)) (Icc u v) ∧
      AbsolutelyContinuousOnInterval (fun s ↦ ∫ x, w s x ∂(μ s)) u v ∧
      (∀ s ∈ Icc u v, Integrable (d s) (μ s)) ∧
      ContinuousOn (fun s ↦ ∫ x, d s x ∂(μ s)) (Icc u v) ∧
      ∀ s ∈ Ioo u v, HasDerivAt (fun t ↦ ∫ x, w t x ∂(μ t))
        (∫ x, d s x ∂(μ s)) s := by
  intro Z w d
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
  let B (x : E) := rho x * ψ x
  let d₀ (s : ℝ) (x : M) :=
    fderiv ℝ B (F (s,x)) (H (s,x) + (1/2 : ℝ) • F (s,x)) +
      B (F (s,x)) * (1 - ‖H (s,x)‖ ^ 2)
  have hB : ContDiff ℝ 1 B := (contDiff_fixedGaussian 1).mul hψ
  have hBsupport : tsupport B ⊆ tsupport ψ :=
    closure_mono fun x hx ↦ by
      by_contra hn
      exact hx (by simp only [B, notMem_support.mp hn, mul_zero])
  have hOne (s : ℝ) (hs : s ∈ Icc u v) (x : M) (hx : F (s,x) ∈ tsupport ψ) : ∑ i, χ i x = 1 :=
    hSum x (hTube ⟨s,hs⟩ (mem_univ _) x hx)
  have hχm (i : Fin n) : Measurable (χ i) := (hχ i).2.2.2.1.continuous.measurable
  have hχs (i : Fin n) : support (χ i) ⊆ (a (j i)).source :=
    (subset_tsupport _).trans (hχ i).2.2.1
  have hw (s : ℝ) (hs : s ∈ Icc u v) : ∀ x ∈ support (w s), ∑ i, χ i x = 1 := by
    intro x hx
    apply hOne s hs x
    exact hBsupport (subset_tsupport B hx)
  have hd (s : ℝ) (hs : s ∈ Icc u v) : ∀ x ∈ support (d s), ∑ i, χ i x = 1 := by
    intro x hx
    apply hOne s hs x
    by_contra hn
    have hval : ψ (F (s,x)) = 0 := notMem_support.mp fun hm ↦ hn (subset_tsupport _ hm)
    have hgrad : gradient ψ (F (s,x)) = 0 := by simp [gradient, fderiv_of_notMem_tsupport ℝ hn]
    exact hx (by simp only [d, hval, hgrad, inner_zero_left, zero_mul, sub_zero, mul_zero])
  have hd₀ (s : ℝ) (hs : s ∈ Icc u v) : ∀ x ∈ support (d₀ s), ∑ i, χ i x = 1 := by
    intro x hx
    apply hOne s hs x
    by_contra hn
    have hnB : F (s,x) ∉ tsupport B := fun hm ↦ hn (hBsupport hm)
    have hval : B (F (s,x)) = 0 := notMem_support.mp fun hm ↦ hnB (subset_tsupport _ hm)
    exact hx (by simp only [d₀, hval, fderiv_of_notMem_tsupport ℝ hnB, zero_apply, zero_mul, add_zero])
  have hwCont : ContinuousOn (fun z : ℝ × M ↦ w z.1 z.2) (I ×ˢ (univ : Set M)) :=
    hB.continuous.comp_continuousOn hFcont
  have hGrad : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hψ.continuous_fderiv one_ne_zero)
  have hZ : ContinuousOn (fun z : ℝ × M ↦ Z z.1 z.2) (I ×ˢ (univ : Set M)) :=
    hH.add (continuousOn_const.smul hK)
  have hdCont : ContinuousOn (fun z : ℝ × M ↦ d z.1 z.2) (I ×ˢ (univ : Set M)) :=
    ((contDiff_fixedGaussian 1).continuous.comp_continuousOn hFcont).mul
      (((hGrad.comp_continuousOn hFcont).inner hZ).sub
        ((hψ.continuous.comp_continuousOn hFcont).mul (hZ.norm.pow 2)))
  have hd₀Cont : ContinuousOn (fun z : ℝ × M ↦ d₀ z.1 z.2) (I ×ˢ (univ : Set M)) :=
    (((hB.continuous_fderiv one_ne_zero).comp_continuousOn hFcont).clm_apply
      (hH.add (continuousOn_const.smul hFcont))).add
        (hwCont.mul (continuousOn_const.sub (hH.norm.pow 2)))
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
  have hSliceCont (W : ℝ × M → ℝ) (hW : ContinuousOn W (I ×ˢ (univ : Set M)))
      (s : ℝ) (hs : s ∈ Icc u v) : Continuous (fun x ↦ W (s,x)) := by
    apply continuousOn_univ.mp
    exact hW.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ ↦ ⟨hJ hs, mem_univ _⟩)
  have hwSum (s : ℝ) (hs : s ∈ Icc u v) :=
    hIntegrate s hs (w s) (hSliceCont _ hwCont s hs) (hw s hs)
  have hd₀Sum (s : ℝ) (hs : s ∈ Icc u v) :=
    hIntegrate s hs (d₀ s) (hSliceCont _ hd₀Cont s hs) (hd₀ s hs)
  have hTime := time_regular_integral_gramArea_of_compact_partition hI huv hJ μ F a p hp hInv
    hF hFrame hμ j χ C hχm hχs hC hCc hCU hCEq (fun z ↦ w z.1 z.2) hwCont hw
  have hdTime := time_regular_integral_gramArea_of_compact_partition hI huv hJ μ F a p hp hInv
    hF hFrame hμ j χ C hχm hχs hC hCc hCU hCEq (fun z ↦ d z.1 z.2) hdCont hd
  refine ⟨hTime.2.1, hTime.2.2 (fun l ↦ hB.comp_contDiffOn ((hF l).of_le (by norm_num))),
    hdTime.1, hdTime.2.1, ?_⟩
  intro s hs
  have hsJ : s ∈ Icc u v := Ioo_subset_Icc_self hs
  have hsub : Ioo u v ⊆ I := Ioo_subset_Icc_self.trans hJ
  have hLocal (i : Fin n) :
      HasDerivAt (fun t ↦ ∫ z, C i z * (w t (p (j i) z) * J (j i) t z))
        (∫ z, C i z * (d₀ s (p (j i) z) * J (j i) s z)) s := by
    let : (volume : Measure Plane).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    have hF' := (hF (j i)).mono (prod_mono hsub (Subset.rfl : (a (j i)).target ⊆ _))
    have hBw : ContDiffOn ℝ 1 (B ∘ f (j i)) (Ioo u v ×ˢ (a (j i)).target) :=
      hB.comp_contDiffOn (hF'.of_le (by norm_num))
    have h := hasDerivAt_integral_chartArea_of_normalized_vector_mcf (F := f (j i))
      (χ := C i) (ψ := B ∘ f (j i)) (volume : Measure Plane) frame isOpen_Ioo (a (j i)).open_target hs
      hF' (fun z hz ↦ hFrame _ z ⟨hsub hz.1,hz.2⟩)
      (fun z hz ↦ hFlow _ z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩) hBw (hC i) (hCc i) (hCU i)
    refine h.congr_deriv (integral_congr_ae (ae_of_all _ fun z ↦ ?_))
    by_cases hz : z ∈ (a (j i)).target
    · have hAt : DifferentiableAt ℝ (f (j i)) (s,z) :=
        (hF'.differentiableOn (by norm_num)).differentiableAt
          ((isOpen_Ioo.prod (a (j i)).open_target).mem_nhds ⟨hs,hz⟩)
      have hV := hFlow (j i) (s,z) ⟨hsJ,hz⟩
      have hn : ((Nat.succ 1 : ℕ) : ℝ) / 2 = 1 := by norm_num
      simp only [hn, fderiv_comp (s,z) (hB.differentiable_one _) hAt,
        ContinuousLinearMap.comp_apply, d₀, J, f, hHChart (j i) s hsJ z hz, hV,
        Function.comp_apply]
    · simp only [show C i z = 0 from materialChartCutoff_apply_of_notMem_target _ _ hz, zero_mul]
  have hSumDeriv := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hLocal i)
  have hSumDeriv' := hSumDeriv.congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem hs).mono fun t ht ↦ (hwSum t (Ioo_subset_Icc_self ht)).2)
  have hDeriv := hSumDeriv'.congr_deriv (hd₀Sum s hsJ).2.symm
  let Ft (x : M) := F (s,x)
  have hFtC : Continuous Ft := continuousOn_univ.mp (hFcont.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ _ ↦ ⟨hJ hsJ,mem_univ _⟩))
  have hFtProper : IsProperMap Ft := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hFtC, fun T hT ↦ ?_⟩
    let sJ : Icc u v := ⟨s,hsJ⟩
    have hh := (hTrack.isCompact_preimage (isCompact_singleton (x := sJ) |>.prod hT)).image continuous_snd
    convert hh using 1
    ext x
    constructor
    · intro hx
      exact ⟨(sJ,x), ⟨mem_singleton _,hx⟩, rfl⟩
    · rintro ⟨⟨t,y⟩, ht, rfl⟩
      have he : t = sJ := ht.1
      exact he ▸ ht.2
  have hCov (x : M) : ∃ l, x ∈ (a l).source := mem_iUnion.mp (hCover.symm ▸ mem_univ x)
  have hFtD (l : ℕ) : ContDiffOn ℝ 2 (Ft ∘ p l) (a l).target :=
    (hF l).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz ↦ ⟨hJ hsJ,hz⟩)
  have hFtFrame (l : ℕ) (z : Plane) (hz : z ∈ (a l).target) :
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (Ft ∘ p l) z (frame i)) := by
    have hh : DifferentiableAt ℝ (fun w : ℝ × Plane ↦ F (w.1,p l w.2)) (s,z) :=
      ((hF l).differentiableOn (by norm_num)).differentiableAt
      ((hI.prod (a l).open_target).mem_nhds ⟨hJ hsJ,hz⟩)
    simpa only [Ft, Function.comp_def, fderiv_material_spatial_slice hh] using hFrame l (s,z) ⟨hJ hsJ,hz⟩
  let _ : IsFiniteMeasureOnCompacts (μ s) := hFin s hsJ
  exact hDeriv.congr_deriv (integral_fixedGaussian_raw_eq_normalDefect a p hCov Ft
    (fun x ↦ H (s,x)) (fun x ↦ K (s,x)) hFtProper hChart hp hInv ha hFtD hFtFrame
    (fun l z hz ↦ hHChart l s hsJ z hz) (fun l z hz ↦ hKChart l s hsJ z hz) (μ s)
    (hμ s (hJ hsJ)) hψ hψComp (hdTime.1 s hsJ))

set_option maxHeartbeats 500000 in
/-- The normalized defect fields and local area finiteness follow from the
regular chart geometry of the prescribed material Gram measures. -/
public theorem exists_time_regular_fixedGaussian_gramArea_of_normalized_mcf [LocallyCompactSpace M]
    {I : Set ℝ} (hI : IsOpen I) {u v : ℝ} (huv : u ≤ v) (hJ : Icc u v ⊆ I)
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ j, (a j).source) = univ)
    (hChart : ∀ j, ContMDiffOn Model Model ∞ (a j).symm (a j).target)
    (p : ℕ → Plane → M) (hp : ∀ j, Measurable (p j))
    (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (ha : ∀ j l, ContDiffOn ℝ 2 ((a j).symm.trans (a l)) ((a j).symm.trans (a l)).source)
    (F : ℝ × M → E)
    (hTrack : IsProperMap (fun q : Icc u v × M ↦ (q.1, F (q.1, q.2))))
    (hF : ∀ j, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1, p j z.2)) (I ×ˢ (a j).target))
    (hFrame : ∀ j z, z ∈ I ×ˢ (a j).target →
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun w : ℝ × Plane ↦ F (w.1,p j w.2)) z
        (0,frame i)))
    (hFlow : ∀ j z, z ∈ Icc u v ×ˢ (a j).target →
      fderiv ℝ (fun w : ℝ × Plane ↦ F (w.1,p j w.2)) z (1,0) =
        chartMeanCurvatureVector (fun w ↦ F (z.1,p j w)) frame z.2 + (1/2 : ℝ) • F (z.1,p j z.2))
    (μ : ℝ → Measure M)
    (hμ : ∀ s ∈ I, ∀ j, (μ s).restrict (a j).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p j z)) (a j).target)).map (p j)) :
    ∃ H K : ℝ × M → E,
      ContinuousOn H (I ×ˢ (univ : Set M)) ∧ ContinuousOn K (I ×ˢ (univ : Set M)) ∧
      (∀ j s, s ∈ Icc u v → ∀ z ∈ (a j).target,
        H (s,p j z) = chartMeanCurvatureVector (fun w ↦ F (s,p j w)) frame z) ∧
      (∀ j s, s ∈ I → ∀ z ∈ (a j).target,
        K (s,p j z) = (tangentSpan (fun w ↦ F (s,p j w)) z)ᗮ.starProjection (F (s,p j z))) ∧
      ∀ (ψ : E → ℝ), ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      let Z (s : ℝ) (x : M) := H (s,x) + (1/2 : ℝ) • K (s,x)
      let w (s : ℝ) (x : M) := rho (F (s,x)) * ψ (F (s,x))
      let d (s : ℝ) (x : M) := rho (F (s,x)) *
        (⟪gradient ψ (F (s,x)), Z s x⟫_ℝ - ψ (F (s,x)) * ‖Z s x‖ ^ 2)
      ContinuousOn (fun s ↦ ∫ x, w s x ∂(μ s)) (Icc u v) ∧
        AbsolutelyContinuousOnInterval (fun s ↦ ∫ x, w s x ∂(μ s)) u v ∧
        (∀ s ∈ Icc u v, Integrable (d s) (μ s)) ∧
        ContinuousOn (fun s ↦ ∫ x, d s x ∂(μ s)) (Icc u v) ∧
        ∀ s ∈ Ioo u v, HasDerivAt (fun t ↦ ∫ x, w t x ∂(μ t))
          (∫ x, d s x ∂(μ s)) s := by
  have hFcont := continuousOn_of_material_chart_representatives hI a hCover p hInv F
    (fun l ↦ (hF l).continuousOn)
  have ha₁ (l j : ℕ) := (ha l j).of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have hCov (x : M) : ∃ l, x ∈ (a l).source := mem_iUnion.mp (hCover.symm ▸ mem_univ x)
  obtain ⟨K,V,hK,hV,hKChart,hVChart,_⟩ :=
    exists_materialNormalPosition_velocity hI a p hInv ha₁ hCov F 0 hF hFrame
  have hK' (j : ℕ) (s : ℝ) (hs : s ∈ I) (z : Plane) (hz : z ∈ (a j).target) :
      K (s,p j z) = (tangentSpan (fun w ↦ F (s,p j w)) z)ᗮ.starProjection (F (s,p j z)) := by
    simpa only [sub_zero] using hKChart j s hs z hz
  let H := V - (1/2 : ℝ) • F
  have hH : ContinuousOn H (I ×ˢ (univ : Set M)) :=
    hV.sub (continuousOn_const.smul hFcont)
  have hHChart (j : ℕ) (s : ℝ) (hs : s ∈ Icc u v) (z : Plane) (hz : z ∈ (a j).target) :
      H (s,p j z) = chartMeanCurvatureVector (fun w ↦ F (s,p j w)) frame z := by
    change V (s,p j z) - (1/2 : ℝ) • F (s,p j z) = _
    rw [hVChart j s (hJ hs) z hz, hFlow j (s,z) ⟨hs,hz⟩, add_sub_cancel_right]
  have hFin (s : ℝ) (hs : s ∈ Icc u v) : IsFiniteMeasureOnCompacts (μ s) := by
    refine { lt_top_of_isCompact := fun B hB ↦ ?_ }
    obtain ⟨C,hC,hle⟩ := exists_uniform_material_mass_le_of_chart_restrict hI
      (isCompact_singleton (x := s)) (singleton_subset_iff.mpr (hJ hs)) a hCover p hp hInv F
      (fun l ↦ (hF l).of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)) hμ hB
    exact (hle s (mem_singleton s)).trans_lt hC
  refine ⟨H,K,hH,hK,hHChart,hK',fun ψ hψ hψComp ↦ ?_⟩
  exact time_regular_fixedGaussian_gramArea_of_normalized_mcf hI huv hJ a hCover hChart
    p hp hInv ha F H K hTrack hF hFrame hFlow hH hHChart
    hK (fun j s hs ↦ hK' j s (hJ hs)) μ hFin hμ hψ hψComp

end LeanGeometry.Ilmanen1995
