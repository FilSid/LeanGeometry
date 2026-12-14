module

public import LeanGeometry.Ilmanen1995.VectorFirstVariation
public import LeanGeometry.Ilmanen1995.GaussianSquare
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pointwise variation of a fixed Gaussian in a normalized material chart -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Huisken1990 MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace Topology

local notation "rho" => fun x ↦ backwardGaussian 2 0 x (-1)

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Smoothness of the fixed centered Gaussian at scale one. -/
public theorem contDiff_fixedGaussian (n : ℕ∞ω) : ContDiff ℝ n (rho : E → ℝ) := by
  have h : ContDiff ℝ n (fun x : E ↦ ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  simp only [backwardGaussian, div_eq_mul_inv]
  exact contDiff_const.mul ((h.neg.mul contDiff_const).exp)

private theorem hasFDerivAt_fixedGaussian (x : E) :
    HasFDerivAt (rho : E → ℝ) ((-rho x / 2) • innerSL ℝ x) x := by
  simpa only [sub_neg_eq_add, zero_add, mul_one] using hasFDerivAt_backwardGaussian_space 2 0 (-1) x

private theorem differentiableAt_materialVelocity {F : ℝ × X → E} {t : ℝ} {x : X}
    (hF : ContDiffAt ℝ 2 F (t,x)) :
    DifferentiableAt ℝ (fun z ↦ fderiv ℝ F (t,z) (1,0)) x := by
  have hD := ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hV := hD.clm_apply (hasFDerivAt_const ((1,0) : ℝ × X) (t,x))
  exact (hV.comp x (hasFDerivAt_prodMk_right t x)).differentiableAt

private theorem fderiv_chartSlice {F : ℝ × X → E} {t : ℝ} {x : X}
    (hF : DifferentiableAt ℝ F (t,x)) (w : X) :
    fderiv ℝ (fun z ↦ F (t,z)) x w = fderiv ℝ F (t,x) (0,w) := by
  change fderiv ℝ (F ∘ Prod.mk t) x w = _
  rw [(hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv]
  rfl

private theorem chartTangentDivergence_add (F : X → E) {n : ℕ} (e : Fin n → X)
    {g h : X → E} {x : X} (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    chartTangentDivergence F e (g + h) x =
      chartTangentDivergence F e g x + chartTangentDivergence F e h x := by
  simp only [chartTangentDivergence, fderiv_add hg hh, add_apply,
    inner_add_right, Finset.sum_add_distrib]

private theorem chartTangentDivergence_const_smul (F : X → E) {n : ℕ} (e : Fin n → X)
    {g : X → E} {x : X} (c : ℝ) :
    chartTangentDivergence F e (c • g) x = c * chartTangentDivergence F e g x := by
  simp only [chartTangentDivergence, fderiv_const_smul_field, Pi.smul_apply,
    smul_apply, real_inner_smul_right, Finset.mul_sum]

variable [FiniteDimensional ℝ E]

/-- An affine dilation velocity adds half the dimension to the material
area derivative of the normalized mean-curvature flow. -/
public theorem hasDerivAt_chartArea_of_normalized_vector_mcf
    {n : ℕ} {F : ℝ × X → E} {t : ℝ} {x : X}
    (e : Fin n → X) (hF : ContDiffAt ℝ 2 F (t,x))
    (hFrame : LinearIndependent ℝ (fun i ↦ fderiv ℝ F (t,x) (0,e i)))
    (hFlow : ∀ᶠ z in 𝓝 x, fderiv ℝ F (t,z) (1,0) =
      chartMeanCurvatureVector (fun y ↦ F (t,y)) e z + (1/2 : ℝ) • F (t,z)) :
    let J (s : ℝ) := Real.sqrt (chartMetric F e (s,x)).det
    let H := chartMeanCurvatureVector (fun z ↦ F (t,z)) e x
    HasDerivAt J (((n : ℝ) / 2 - ‖H‖ ^ 2) * J t) t := by
  intro J H
  let Ft (z : X) := F (t,z)
  let V (z : X) := fderiv ℝ F (t,z) (1,0)
  let Hr : X → E := V - (1/2 : ℝ) • Ft
  let W (i : Fin n) := fderiv ℝ Ft x (e i)
  let L := Submodule.span ℝ (range W)
  have hFt : ContDiffAt ℝ 2 Ft x := hF.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hFtD := hFt.differentiableAt (by norm_num)
  have hv : LinearIndependent ℝ W := by
    simpa only [W, Ft, fderiv_chartSlice (hF.differentiableAt (by norm_num))] using hFrame
  have hDim : Module.finrank ℝ L = n := by rw [finrank_span_eq_card hv, Fintype.card_fin]
  let b := (stdOrthonormalBasis ℝ L).reindex (finCongr hDim)
  have hSelf : chartTangentDivergence Ft e Ft x = n := by
    have hh := frameTangentialDivergence_eq_material_dual_trace (Y := id) e hFtD
      differentiableAt_id hv b
    rw [show id ∘ Ft = Ft from rfl] at hh
    change frameTangentialDivergence (fun i ↦ (b i : E)) id (Ft x) =
      chartTangentDivergence Ft e Ft x at hh
    rw [← hh]
    have hnorm (i : Fin n) : ‖(b i : E)‖ = 1 := b.norm_eq_one i
    simp only [frameTangentialDivergence, fderiv_id, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq, hnorm, one_pow, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hHrD : DifferentiableAt ℝ Hr x :=
    (differentiableAt_materialVelocity hF).sub (hFtD.const_smul _)
  have hHr : ∀ᶠ z in 𝓝 x, Hr z = chartMeanCurvatureVector Ft e z :=
    hFlow.mono fun z hz ↦ by
      change fderiv ℝ F (t,z) (1,0) - (1/2 : ℝ) • F (t,z) = _
      rw [hz, add_sub_cancel_right]
  have hN : ∀ᶠ z in 𝓝 x, ∀ i, ⟪fderiv ℝ Ft z (e i), Hr z⟫_ℝ = 0 := by
    filter_upwards [hHr] with z hz i
    rw [hz]
    let Lz := Submodule.span ℝ (range (fun i ↦ fderiv ℝ Ft z (e i)))
    exact (Submodule.mem_orthogonal _ _).mp (Submodule.starProjection_apply_mem Lzᗮ _) _
      (Submodule.subset_span (mem_range_self i))
  have hTrace := chartTangentDivergence_eq_neg_inner_mean_of_normal Ft e hFt hHrD hN
  rw [hHr.self_of_nhds, real_inner_self_eq_norm_sq] at hTrace
  have hV : Hr + (1/2 : ℝ) • Ft = V := sub_add_cancel V _
  have hVD : chartTangentDivergence Ft e V x = (n : ℝ) / 2 - ‖H‖ ^ 2 := by
    rw [← hV, chartTangentDivergence_add Ft e hHrD (hFtD.const_smul _),
      chartTangentDivergence_const_smul, hSelf, hTrace]
    dsimp [H]
    ring
  have hh := hasDerivAt_chartArea_of_vector_velocity e hF hFrame
  change HasDerivAt J (J t * chartTangentDivergence Ft e V x) t at hh
  rw [hVD, mul_comm] at hh
  exact hh

private theorem frameTangentialDivergence_weightedPosition_general {n : ℕ}
    (L : Submodule ℝ E) (b : OrthonormalBasis (Fin n) ℝ L)
    {B : E → ℝ} {x : E} (hB : DifferentiableAt ℝ B x) :
    frameTangentialDivergence (fun i ↦ (b i : E)) (fun y ↦ (B y / 2) • y) x =
      (n : ℝ) / 2 * B x + (fderiv ℝ B x (L.starProjection x)) / 2 := by
  have hY := (hB.hasFDerivAt.mul_const ((2 : ℝ)⁻¹)).smul (hasFDerivAt_id x)
  have hterm (i : Fin n) :
      ⟪(b i : E), fderiv ℝ (fun y ↦ (B y / 2) • y) x (b i : E)⟫_ℝ =
        B x / 2 + (⟪(b i : E), x⟫_ℝ * fderiv ℝ B x (b i : E)) / 2 := by
    have hnorm : ‖(b i : E)‖ = 1 := b.norm_eq_one i
    simp only [div_eq_mul_inv]
    rw [show fderiv ℝ (fun y ↦ (B y * 2⁻¹) • y) x = _ from hY.fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, ContinuousLinearMap.id_apply, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one, smul_eq_mul, id_eq]
    ring
  have hsum : ∑ i, ⟪(b i : E), x⟫_ℝ • (b i : E) = L.starProjection x := by
    have h := congrArg (fun z : L ↦ (z : E)) (b.orthogonalProjectionOnto_apply_eq_sum x)
    simpa only [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_sum,
      Submodule.coe_smul] using h.symm
  have hlinear : ∑ i, ⟪(b i : E), x⟫_ℝ * fderiv ℝ B x (b i : E) =
      fderiv ℝ B x (L.starProjection x) := by
    rw [← hsum, map_sum]
    simp only [map_smul, smul_eq_mul]
  simp only [frameTangentialDivergence, hterm, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, hlinear]
  ring

/-- The raw normalized variation splits into a compact ambient divergence,
its mean-curvature pairing, and the fixed-Gaussian normal-defect evolution. -/
public theorem fixedGaussian_normalized_variation_identity {n : ℕ}
    (L : Submodule ℝ E) (b : OrthonormalBasis (Fin n) ℝ L)
    (x H : E) (hH : H ∈ Lᗮ) {ψ : E → ℝ} (hψ : DifferentiableAt ℝ ψ x) :
    let B (z : E) := rho z * ψ z
    let Y (z : E) := (B z / 2) • z
    let Z := H + (1/2 : ℝ) • Lᗮ.starProjection x
    fderiv ℝ B x (H + (1/2 : ℝ) • x) + B x * ((n : ℝ)/2 - ‖H‖ ^ 2) =
      frameTangentialDivergence (fun i ↦ (b i : E)) Y x + ⟪H,Y x⟫_ℝ +
        rho x * (⟪gradient ψ x,Z⟫_ℝ - ψ x * ‖Z‖ ^ 2) := by
  intro B Y Z
  have hρ := hasFDerivAt_fixedGaussian x
  have hB := hρ.mul hψ.hasFDerivAt
  have hZ : Z ∈ Lᗮ := Lᗮ.add_mem hH (Lᗮ.smul_mem _ (Lᗮ.starProjection_apply_mem x))
  have hHX : ⟪H,x⟫_ℝ = ⟪H,Lᗮ.starProjection x⟫_ℝ := by
    conv_lhs => rw [← L.starProjection_add_starProjection_orthogonal x]
    rw [inner_add_right, L.inner_left_of_mem_orthogonal (L.starProjection_apply_mem x) hH, zero_add]
  have hXZ : ⟪x,Z⟫_ℝ = ⟪Lᗮ.starProjection x,Z⟫_ℝ := by
    conv_lhs => rw [← L.starProjection_add_starProjection_orthogonal x]
    rw [inner_add_left, L.inner_right_of_mem_orthogonal (L.starProjection_apply_mem x) hZ, zero_add]
  have hD : fderiv ℝ B x (H+(1/2 : ℝ) • x) =
      fderiv ℝ B x Z + (fderiv ℝ B x (L.starProjection x))/2 := by
    have hEq : H + (1/2 : ℝ) • x = Z + (1/2 : ℝ) • L.starProjection x := by
      dsimp [Z]
      conv_lhs => rw [← L.starProjection_add_starProjection_orthogonal x]
      rw [smul_add, add_comm ((1/2 : ℝ) • L.starProjection x), ← add_assoc]
    rw [hEq, map_add, map_smul, smul_eq_mul]
    ring
  have hBZ : fderiv ℝ B x Z =
      rho x * ⟪gradient ψ x,Z⟫_ℝ - (rho x * ψ x / 2) * ⟪x,Z⟫_ℝ := by
    rw [show fderiv ℝ B x = _ from hB.fderiv]
    simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      inner_gradient_left]
    ring
  have hNorm : ‖Z‖ ^ 2 = ⟪H,Z⟫_ℝ + ⟪x,Z⟫_ℝ / 2 := by
    rw [← real_inner_self_eq_norm_sq, hXZ]
    conv_lhs => lhs; change H + (1 / 2 : ℝ) • Lᗮ.starProjection x
    rw [inner_add_left, real_inner_smul_left]
    ring
  have hHZ : ⟪H,Z⟫_ℝ = ‖H‖ ^ 2 + ⟪H,x⟫_ℝ / 2 := by
    change ⟪H,H + (1 / 2 : ℝ) • Lᗮ.starProjection x⟫_ℝ = _
    rw [inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right, ← hHX]
    ring
  rw [hD, hBZ, show frameTangentialDivergence (fun i ↦ (b i : E)) Y x = _ from
      frameTangentialDivergence_weightedPosition_general L b hB.differentiableAt,
    show ⟪H,Y x⟫_ℝ = B x / 2 * ⟪H,x⟫_ℝ from real_inner_smul_right _ _ _,
    hNorm, hHZ]
  dsimp [B]
  ring

omit [NormedSpace ℝ X] in
private theorem continuous_mul_of_tsupport_subset {U : Set X} (hU : IsOpen U)
    {f g : X → ℝ} (hf : Continuous f) (hg : ContinuousOn g U)
    (hSupport : tsupport f ⊆ U) : Continuous (fun x ↦ f x * g x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact hf.continuousAt.mul (hg.continuousAt (hU.mem_nhds hx))
  · have hOpen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
    have hOutside : ∀ᶠ y in 𝓝 x, y ∉ tsupport f :=
      hOpen.eventually_mem (fun h ↦ hx (hSupport h))
    apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [hOutside] with y hy
    have hy0 : f y = 0 := notMem_support.mp (fun h ↦ hy (subset_tsupport f h))
    rw [hy0, zero_mul]

/-- Differentiate a weighted chart area under the time integral for a compact chart cutoff. -/
public theorem hasDerivAt_integral_chartArea_of_normalized_vector_mcf [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]
    {n : ℕ} (e : Fin n → X) {I : Set ℝ} {U : Set X} (hI : IsOpen I) (hU : IsOpen U)
    {t : ℝ} (ht : t ∈ I) {F : ℝ × X → E} (hF : ContDiffOn ℝ 2 F (I ×ˢ U))
    (hFrame : ∀ z ∈ I ×ˢ U, LinearIndependent ℝ (fun i ↦ fderiv ℝ F z (0, e i)))
    (hFlow : ∀ z ∈ I ×ˢ U, fderiv ℝ F z (1, 0) =
      chartMeanCurvatureVector (fun y ↦ F (z.1, y)) e z.2 + (1/2 : ℝ) • F z)
    {ψ : ℝ × X → ℝ} (hψ : ContDiffOn ℝ 1 ψ (I ×ˢ U))
    {χ : X → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    HasDerivAt
      (fun s ↦ ∫ x, χ x * (ψ (s, x) * Real.sqrt (Huisken1990.chartMetric F e (s, x)).det) ∂μ)
      (∫ x, χ x * ((fderiv ℝ ψ (t, x) (1, 0) +
        ψ (t, x) * ((n : ℝ) / 2 - ‖chartMeanCurvatureVector (fun y ↦ F (t, y)) e x‖ ^ 2)) *
        Real.sqrt (Huisken1990.chartMetric F e (t, x)).det) ∂μ) t := by
  let K := tsupport χ
  let J (z : ℝ × X) := Real.sqrt (Huisken1990.chartMetric F e z).det
  let P := fun z ↦ ψ z * J z
  let dP (z : ℝ × X) := fderiv ℝ P z (1, 0)
  let A (s : ℝ) (x : X) := χ x * P (s, x)
  let dA (s : ℝ) (x : X) := χ x * dP (s, x)
  have hIU := hI.prod hU
  have hP : ContDiffOn ℝ 1 P (I ×ˢ U) :=
    hψ.mul (contDiffOn_vector_chart_area_density e hIU hF hFrame)
  have hdP : ContinuousOn dP (I ×ˢ U) :=
    (hP.continuousOn_fderiv_of_isOpen hIU le_rfl).clm_apply continuousOn_const
  have hχ0 (x : X) (hx : x ∉ K) : χ x = 0 :=
    notMem_support.mp fun hn ↦ hx (subset_tsupport χ hn)
  have hACont (s : ℝ) (hs : s ∈ I) : Continuous (A s) :=
    continuous_mul_of_tsupport_subset hU hχ
      (hP.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx ↦ ⟨hs, hx⟩)) hχU
  have hdACont (s : ℝ) (hs : s ∈ I) : Continuous (dA s) :=
    continuous_mul_of_tsupport_subset hU hχ
      (hdP.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx ↦ ⟨hs, hx⟩)) hχU
  have hTime (s : ℝ) (hs : s ∈ I) (x : X) : HasDerivAt (fun r ↦ A r x) (dA s x) s := by
    by_cases hx : x ∈ K
    · have hz : (s, x) ∈ I ×ˢ U := ⟨hs, hχU hx⟩
      have hPd := (hP.differentiableOn one_ne_zero).differentiableAt (hIU.mem_nhds hz)
      have hd : HasDerivAt (fun r : ℝ ↦ P (r, x)) (dP (s, x)) s := by
        have hLine : HasDerivAt (fun r : ℝ ↦ (r, x)) (1, 0) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
        exact hPd.hasFDerivAt.comp_hasDerivAt s hLine
      exact hd.const_mul (χ x)
    · simpa only [A, dA, hχ0 x hx, zero_mul] using hasDerivAt_const s (0 : ℝ)
  obtain ⟨ε, hε, hεI⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds ht)
  let B := Metric.closedBall t (ε / 2)
  have hBI : B ⊆ I := (Metric.closedBall_subset_ball (by linarith)).trans hεI
  have hB : IsCompact B := isCompact_closedBall _ _
  have hBK : B ×ˢ K ⊆ I ×ˢ U := Set.prod_mono hBI hχU
  have hdAK : ContinuousOn (fun z : ℝ × X ↦ χ z.2 * dP z) (B ×ˢ K) :=
    (hχ.comp continuous_snd).continuousOn.mul (hdP.mono hBK)
  obtain ⟨C₀, hC₀⟩ := (hB.prod hχc).exists_bound_of_continuousOn hdAK
  let bound : X → ℝ := K.indicator (fun _ ↦ max 0 C₀)
  have hK : MeasurableSet K := (isClosed_tsupport χ).measurableSet
  have hBoundInt : Integrable bound μ := by
    rw [show bound = K.indicator (fun _ : X ↦ max 0 C₀) from rfl, integrable_indicator_iff hK]
    exact integrableOn_const (hχc.measure_lt_top.ne)
  have hBound : ∀ x s, s ∈ B → ‖dA s x‖ ≤ bound x := by
    intro x s hs
    by_cases hx : x ∈ K
    · change ‖dA s x‖ ≤ K.indicator (fun _ ↦ max 0 C₀) x
      rw [indicator_of_mem hx]
      exact (hC₀ (s, x) ⟨hs, hx⟩).trans (le_max_right _ _)
    · simp only [dA, hχ0 x hx, zero_mul, norm_zero, bound, indicator_of_notMem hx, le_refl]
  have hN : ∀ᶠ s in 𝓝 t, s ∈ B := Metric.closedBall_mem_nhds _ (by positivity)
  have hIntegrable : Integrable (A t) μ :=
    (hACont t ht).integrable_of_hasCompactSupport hχc.mul_right
  have hIntegral := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := A) (F' := dA) (bound := bound) hN
    (hN.mono fun s hs ↦ (hACont s (hBI hs)).aestronglyMeasurable) hIntegrable
    ((hdACont t ht).aestronglyMeasurable)
    (Eventually.of_forall fun x s hs ↦ hBound x s hs) hBoundInt
    (Eventually.of_forall fun x s hs ↦ hTime s (hBI hs) x)).2
  refine hIntegral.congr_deriv ?_
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ K
  · have hxU := hχU hx
    have hFx := (hF (t, x) ⟨ht, hxU⟩).contDiffAt (hIU.mem_nhds ⟨ht, hxU⟩)
    have hFlow' : ∀ᶠ y in 𝓝 x,
        fderiv ℝ F (t, y) (1, 0) = chartMeanCurvatureVector (fun z ↦ F (t, z)) e y + (1/2 : ℝ) • F (t,y) :=
      (hU.eventually_mem hxU).mono fun y hy ↦ hFlow (t, y) ⟨ht, hy⟩
    have hJ := hasDerivAt_chartArea_of_normalized_vector_mcf e hFx (hFrame (t, x) ⟨ht, hxU⟩) hFlow'
    have hψD : HasDerivAt (fun s : ℝ ↦ ψ (s, x)) (fderiv ℝ ψ (t, x) (1, 0)) t := by
      have hLine : HasDerivAt (fun r : ℝ ↦ (r, x)) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      exact ((hψ.differentiableOn one_ne_zero).differentiableAt
        (hIU.mem_nhds ⟨ht, hxU⟩)).hasFDerivAt.comp_hasDerivAt t hLine
    have hZ := (hTime t ht x).unique ((hψD.fun_mul hJ).const_mul (χ x))
    rw [hZ]
    ring
  · simp only [dA, hχ0 x hx, zero_mul]

end LeanGeometry.Ilmanen1995
