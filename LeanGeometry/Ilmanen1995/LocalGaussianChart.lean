module

public import LeanGeometry.Ilmanen1995.LocalGaussianMonotonicity
public import LeanGeometry.Ilmanen1995.VectorFirstVariation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-! # The localized Gaussian formula in an immersion chart

The chart is expressed relative to the fixed spatial center. The
pointwise formula uses the induced Gram density and vector mean curvature.
The spatial flux is then the very field appearing in chart first variation.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Huisken1990 MeasureTheory Set
open scoped Topology InnerProductSpace

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a vector mean curvature flow chart, the local Gaussian density
satisfies the differential inequality with the actual chart area density,
mean curvature and material divergence. -/
public theorem deriv_localGaussian_chartArea_le {k : ℕ} {F : ℝ × X → E} {t₀ t : ℝ} {x : X}
    (e : Fin k → X) (R tRef : ℝ) (ht : t < t₀) (hF : ContDiffAt ℝ 2 F (t, x))
    (hFrame : LinearIndependent ℝ (fun i ↦ fderiv ℝ F (t, x) (0, e i)))
    (hFlow : ∀ᶠ y in 𝓝 x,
      fderiv ℝ F (t, y) (1, 0) = chartMeanCurvatureVector (fun z ↦ F (t, z)) e y) :
    let Ft : X → E := fun z ↦ F (t, z)
    let H := chartMeanCurvatureVector Ft e x
    let L := Submodule.span ℝ (range (fun i ↦ fderiv ℝ Ft x (e i)))
    let J := fun s ↦ Real.sqrt (chartMetric F e (s, x)).det
    let Y : E → E := eckerGaussianFlux k R tRef t₀ t
    deriv (fun s ↦ eckerCutoff k R tRef (F (s, x)) s *
      (backwardGaussian k t₀ (F (s, x)) s * J s)) t ≤
      J t * (chartTangentDivergence Ft e (Y ∘ Ft) x + ⟪Y (Ft x), H⟫_ℝ -
        eckerCutoff k R tRef (Ft x) t * backwardGaussian k t₀ (Ft x) t *
          ‖H + (2 * (t₀ - t))⁻¹ • Lᗮ.starProjection (Ft x)‖ ^ 2) := by
  dsimp only
  let Ft : X → E := fun z ↦ F (t, z)
  let H := chartMeanCurvatureVector Ft e x
  let v : Fin k → E := fun i ↦ fderiv ℝ Ft x (e i)
  let L := Submodule.span ℝ (range v)
  let J := fun s ↦ Real.sqrt (chartMetric F e (s, x)).det
  let Y : E → E := eckerGaussianFlux k R tRef t₀ t
  have hF₀ := (hF.differentiableAt (by norm_num)).hasFDerivAt
  have hs : HasFDerivAt (fun z : X ↦ (t,z))
      ((0 : X →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ X)) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hFt : HasFDerivAt Ft ((fderiv ℝ F (t,x)).comp
      ((0 : X →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ X))) x := hF₀.comp x hs
  have hvEq (i : Fin k) : v i = fderiv ℝ F (t, x) (0, e i) := by
    change fderiv ℝ Ft x (e i) = _
    rw [hFt.fderiv]
    rfl
  have hv : LinearIndependent ℝ v := by simpa only [← hvEq] using hFrame
  have hDim : Module.finrank ℝ L = k := by
    rw [finrank_span_eq_card hv, Fintype.card_fin]
  let b := (stdOrthonormalBasis ℝ L).reindex (finCongr hDim)
  have hH : H ∈ Lᗮ := Submodule.starProjection_apply_mem _ _
  have hPath : HasDerivAt (fun s ↦ F (s,x)) H t := by
    have hLine : HasDerivAt (fun s : ℝ ↦ (s,x)) (1,0) t := by
      simpa using (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hh := hF₀.comp_hasDerivAt t hLine
    change HasDerivAt (fun s ↦ F (s,x)) (fderiv ℝ F (t,x) (1,0)) t at hh
    rwa [hFlow.self_of_nhds] at hh
  have hJ : HasDerivAt J (-(‖H‖ ^ 2) * J t) t :=
    hasDerivAt_chartArea_of_vector_mcf e hF hFrame hFlow
  have hLe := deriv_eckerCutoff_mul_backwardGaussian_mul_area_le
    L b (0 : E) R tRef ht hPath hH hJ (Real.sqrt_nonneg _)
  dsimp only at hLe
  simp only [sub_zero] at hLe
  have hTrace := frameTangentialDivergence_eq_material_dual_trace e hFt.differentiableAt
    ((contDiff_eckerGaussianFlux k R tRef t₀ t).differentiable (by norm_num) (Ft x)) hv b
  change frameTangentialDivergence (fun i ↦ (b i : E)) Y (Ft x) =
    chartTangentDivergence Ft e (Y ∘ Ft) x at hTrace
  rw [hTrace] at hLe
  exact hLe

/-- Integration by parts of the actual localized Gaussian flux on an open
chart. The correction is the pairing with the material partition cutoff's
gradient. -/
public theorem firstVariation_eckerGaussianFlux_with_cutoff [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]
    {k : ℕ} (e : Fin k → X) (R tRef t₀ t : ℝ) {U : Set X} (hU : IsOpen U)
    {F : X → E} (hF : ContDiffOn ℝ 2 F U)
    (hFrame : ∀ x ∈ U, LinearIndependent ℝ (fun i ↦ fderiv ℝ F x (e i)))
    {χ : X → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    let Y : E → E := eckerGaussianFlux k R tRef t₀ t
    (∫ x, χ x * (surfaceDensity F e x *
      (chartTangentDivergence F e (Y ∘ F) x + ⟪chartMeanCurvatureVector F e x, Y (F x)⟫_ℝ)) ∂μ) =
      -(∫ x, surfaceDensity F e x * ⟪chartGradient F e χ x, Y (F x)⟫_ℝ ∂μ) := by
  exact firstVariation_vector_with_cutoff μ e hU hF
    (fun _ _ ↦ (contDiff_eckerGaussianFlux k R tRef t₀ t).contDiffAt) hFrame hχ hχc hχU

omit [FiniteDimensional ℝ E] in
private theorem fderiv_spatial_slice_eq {F : ℝ × X → E} {t : ℝ} {x v : X}
    (hF : DifferentiableAt ℝ F (t, x)) :
    fderiv ℝ (fun y ↦ F (t, y)) x v = fderiv ℝ F (t, x) (0, v) := by
  change fderiv ℝ (F ∘ Prod.mk t) x v = _
  rw [(hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The same Gram area density is used by time differentiation of the
space-time chart and first variation of its spatial slice. -/
public theorem chartArea_eq_surfaceDensity_spatial_slice {k : ℕ}
    {F : ℝ × X → E} {t : ℝ} {x : X}
    (e : Fin k → X) (hF : DifferentiableAt ℝ F (t, x)) :
    Real.sqrt (chartMetric F e (t,x)).det = surfaceDensity (fun y ↦ F (t,y)) e x := by
  unfold chartMetric surfaceDensity
  simp_rw [fderiv_spatial_slice_eq hF]

/-- Integrate the local Gaussian differential inequality across a single
chart with a compactly supported material partition weight. The chart
first variation replaces the entire ambient flux by the derivative of
that weight. These terms are the ones that cancel on overlaps. -/
public theorem integral_deriv_localGaussian_chartArea_le [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]
    {k : ℕ} {F : ℝ × X → E} {t₀ t : ℝ} (e : Fin k → X) (R tRef : ℝ) (ht : t < t₀)
    {U : Set X} (hU : IsOpen U) (hF : ∀ x ∈ U, ContDiffAt ℝ 2 F (t,x))
    (hFrame : ∀ x ∈ U, LinearIndependent ℝ (fun i ↦ fderiv ℝ F (t,x) (0, e i)))
    (hFlow : ∀ x ∈ U, fderiv ℝ F (t,x) (1,0) =
      chartMeanCurvatureVector (fun y ↦ F (t,y)) e x)
    {χ : X → ℝ} (hχ : ContDiff ℝ 1 χ) (hχ₀ : ∀ x, 0 ≤ χ x)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    let Ft : X → E := fun x ↦ F (t,x)
    let Y : E → E := eckerGaussianFlux k R tRef t₀ t
    let M : ℝ → X → ℝ := fun s x ↦ eckerCutoff k R tRef (F (s,x)) s *
      (backwardGaussian k t₀ (F (s,x)) s * Real.sqrt (chartMetric F e (s,x)).det)
    let D : X → ℝ := fun x ↦
      let L := Submodule.span ℝ (range (fun i ↦ fderiv ℝ Ft x (e i)))
      let H := chartMeanCurvatureVector Ft e x
      χ x * (surfaceDensity Ft e x * (eckerCutoff k R tRef (Ft x) t *
        backwardGaussian k t₀ (Ft x) t * ‖H + (2 * (t₀ - t))⁻¹ • Lᗮ.starProjection (Ft x)‖ ^ 2))
    let P : X → ℝ := fun x ↦ χ x * (surfaceDensity Ft e x *
      (chartTangentDivergence Ft e (Y ∘ Ft) x + ⟪chartMeanCurvatureVector Ft e x, Y (Ft x)⟫_ℝ))
    Integrable (fun x ↦ χ x * deriv (fun s ↦ M s x) t) μ →
    Integrable D μ → Integrable P μ →
    (∫ x, χ x * deriv (fun s ↦ M s x) t ∂μ) ≤
      -(∫ x, surfaceDensity Ft e x * ⟪chartGradient Ft e χ x, Y (Ft x)⟫_ℝ ∂μ) -
      (∫ x, D x ∂μ) := by
  intro Ft Y M D P hDer hD hP
  have hSpatial : ContDiffOn ℝ 2 Ft U := by
    intro x hx
    have hh : ContDiffAt ℝ 2 (fun y : X ↦ (t,y)) x := contDiffAt_const.prodMk contDiffAt_id
    exact ((hF x hx).comp x hh).contDiffWithinAt
  have hFrame' (x : X) (hx : x ∈ U) :
      LinearIndependent ℝ (fun i ↦ fderiv ℝ Ft x (e i)) := by
    simpa only [Ft, fderiv_spatial_slice_eq ((hF x hx).differentiableAt (by norm_num))] using hFrame x hx
  have hDiv : (∫ x, P x ∂μ) =
      -(∫ x, surfaceDensity Ft e x * ⟪chartGradient Ft e χ x, Y (Ft x)⟫_ℝ ∂μ) :=
    firstVariation_eckerGaussianFlux_with_cutoff μ e R tRef t₀ t hU hSpatial hFrame' hχ hχc hχU
  have hIneq : (∫ x, χ x * deriv (fun s ↦ M s x) t ∂μ) ≤ ∫ x, (P x - D x) ∂μ := by
    apply integral_mono hDer (hP.sub hD)
    intro x
    change χ x * deriv (fun s ↦ M s x) t ≤ P x - D x
    by_cases hx : x ∈ U
    · have hLe := deriv_localGaussian_chartArea_le e R tRef ht (hF x hx) (hFrame x hx)
        ((hU.eventually_mem hx).mono hFlow)
      dsimp only at hLe
      rw [chartArea_eq_surfaceDensity_spatial_slice e ((hF x hx).differentiableAt (by norm_num))] at hLe
      refine (mul_le_mul_of_nonneg_left hLe (hχ₀ x)).trans_eq ?_
      dsimp only [P, D, Y, Ft]
      rw [real_inner_comm (chartMeanCurvatureVector _ e x)]
      ring
    · have hZero : χ x = 0 := notMem_support.mp (fun h ↦ hx (hχU (subset_tsupport χ h)))
      dsimp only [P, D]
      simp only [hZero, zero_mul, sub_self, le_refl]
  rw [integral_sub hP hD, hDiv] at hIneq
  exact hIneq

/-- Differentiate the actual chart Gaussian mass with a compact material
test weight. Its derivative is the integral of the pointwise product
derivative, with uniform domination supplied by the chart area theorem. -/
public theorem hasDerivAt_integral_localGaussian_chartArea [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]
    {k : ℕ} (e : Fin k → X) (R tRef t₀ : ℝ)
    {I : Set ℝ} {U : Set X} (hI : IsOpen I) (hU : IsOpen U) {t : ℝ} (ht : t ∈ I)
    (hBefore : ∀ s ∈ I, s < t₀) {F : ℝ × X → E} (hF : ContDiffOn ℝ 2 F (I ×ˢ U))
    (hFrame : ∀ z ∈ I ×ˢ U, LinearIndependent ℝ (fun i ↦ fderiv ℝ F z (0, e i)))
    (hFlow : ∀ z ∈ I ×ˢ U, fderiv ℝ F z (1,0) =
      chartMeanCurvatureVector (fun y ↦ F (z.1,y)) e z.2)
    {χ : X → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    let M : ℝ → X → ℝ := fun s x ↦
      eckerCutoff k R tRef (F (s,x)) s *
        (backwardGaussian k t₀ (F (s,x)) s * Real.sqrt (chartMetric F e (s,x)).det)
    HasDerivAt (fun s ↦ ∫ x, χ x * M s x ∂μ)
      (∫ x, χ x * deriv (fun s ↦ M s x) t ∂μ) t := by
  dsimp only
  let ψ : ℝ × X → ℝ := fun z ↦ eckerCutoff k R tRef (F z) z.1 * backwardGaussian k t₀ (F z) z.1
  let J : ℝ × X → ℝ := fun z ↦ Real.sqrt (chartMetric F e z).det
  have hIU : IsOpen (I ×ˢ U) := hI.prod hU
  have hψ : ContDiffOn ℝ 1 ψ (I ×ˢ U) := by
    intro z hz
    have hFz : ContDiffAt ℝ 1 F z := ((hF z hz).contDiffAt (hIU.mem_nhds hz)).of_le (by norm_num)
    have hWeight := contDiffAt_eckerGaussianWeight (E := E) k R tRef t₀ (z := (F z,z.1))
      (hBefore z.1 hz.1)
    exact (hWeight.comp z (hFz.prodMk contDiffAt_fst)).contDiffWithinAt
  have hInt := hasDerivAt_integral_chartArea_of_vector_mcf μ e hI hU ht
    hF hFrame hFlow hψ hχ hχc hχU
  let M : ℝ → X → ℝ := fun s x ↦
    eckerCutoff k R tRef (F (s,x)) s *
      (backwardGaussian k t₀ (F (s,x)) s * J (s,x))
  have hM (x : X) : (fun s ↦ ψ (s,x) * J (s,x)) = (fun s ↦ M s x) := by
    funext s
    exact mul_assoc _ _ _
  have hInt' := hInt.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    apply integral_congr_ae
    filter_upwards with x
    exact congrArg (χ x * ·) (congrFun (hM x).symm s))
  apply hInt'.congr_deriv
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ U
  · have htx : (t,x) ∈ I ×ˢ U := ⟨ht,hx⟩
    have hPsi := ((hψ (t,x) htx).differentiableWithinAt (by norm_num)).differentiableAt
      (hIU.mem_nhds htx)
    have hLine : HasDerivAt (fun s : ℝ ↦ (s,x)) (1,0) t := by
      simpa using (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hPsiPath : HasDerivAt (fun s ↦ ψ (s,x)) (fderiv ℝ ψ (t,x) (1,0)) t := by
      have hh := hPsi.hasFDerivAt.comp_hasDerivAt t hLine
      exact hh
    have hArea := hasDerivAt_chartArea_of_vector_mcf e ((hF (t,x) htx).contDiffAt (hIU.mem_nhds htx))
      (hFrame (t,x) htx) ((hU.eventually_mem hx).mono fun y hy ↦ hFlow (t,y) ⟨ht,hy⟩)
    have hDer := (hPsiPath.mul hArea).deriv
    change deriv (fun s ↦ ψ (s,x) * J (s,x)) t = _ at hDer
    change _ = χ x * deriv (fun s ↦ M s x) t
    rw [← hM x, hDer]
    ring
  · have hZero : χ x = 0 := notMem_support.mp (fun h ↦ hx (hχU (subset_tsupport χ h)))
    rw [hZero, zero_mul, zero_mul]

end LeanGeometry.Ilmanen1995
