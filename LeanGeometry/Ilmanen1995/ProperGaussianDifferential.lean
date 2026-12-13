module

public import LeanGeometry.Ilmanen1995.GlobalLocalGaussian
public import LeanGeometry.Ilmanen1995.CompactPartitionFlux
public import LeanGeometry.Ilmanen1995.MaterialCutoffPartition
public import LeanGeometry.Ilmanen1995.MaterialNormalField
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Compactly supported Gaussian chart integrals

Spatially compact material weights supported inside an open regular chart
make the localized mass, its pointwise time derivative, the normal defect
and the first-variation flux integrable.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Huisken1990 MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology BigOperators

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

private theorem integrable_mul_of_compact_in_open {U : Set Plane} (hU : IsOpen U)
    {C f : Plane → ℝ} (hC : Continuous C) (hCc : HasCompactSupport C)
    (hCU : tsupport C ⊆ U) (hf : ContinuousOn f U) :
    Integrable (fun z ↦ C z * f z) volume := by
  have hProd : Continuous (fun z ↦ C z * f z) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ U
    · exact hC.continuousAt.mul (hf.continuousAt (hU.mem_nhds hz))
    · apply continuousAt_const.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport C).isOpen_compl.eventually_mem (fun h ↦ hz (hCU h))]
        with y hy
      have hy₀ : C y = 0 := notMem_support.mp fun h ↦ hy (subset_tsupport C h)
      rw [hy₀, zero_mul]
  have hSupport : HasCompactSupport (fun z ↦ C z * f z) := by
    change HasCompactSupport (C * f)
    exact hCc.mul_right
  exact hProd.integrable_of_hasCompactSupport hSupport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem fderiv_slice_apply {F : ℝ × Plane → E} {s : ℝ} {z v : Plane}
    (hF : DifferentiableAt ℝ F (s,z)) :
    fderiv ℝ (fun y ↦ F (s,y)) z v = fderiv ℝ F (s,z) (0,v) := by
  change fderiv ℝ (F ∘ Prod.mk s) z v = _
  rw [(hF.hasFDerivAt.comp z (hasFDerivAt_prodMk_right s z)).fderiv]
  rfl

/-- The four integrability inputs of the local Gaussian chart calculation
follow from smooth vector MCF on the chart and compact support of the
material weight. The defect field is used via its continuity in this chart. -/
public theorem integrable_localGaussian_chart_terms {I : Set ℝ} {U : Set Plane}
    (hI : IsOpen I) (hU : IsOpen U) {R tRef T t : ℝ} (ht : t ∈ I)
    (hBefore : ∀ s ∈ I, s < T) {F : ℝ × Plane → E} (hF : ContDiffOn ℝ 2 F (I ×ˢ U))
    (hFrame : ∀ z ∈ I ×ˢ U, LinearIndependent ℝ (fun i ↦ fderiv ℝ F z (0, frame i)))
    (hFlow : ∀ z ∈ U, fderiv ℝ F (t,z) (1,0) =
      chartMeanCurvatureVector (fun y ↦ F (t,y)) frame z)
    {C δ : Plane → ℝ} (hC : Continuous C) (hCc : HasCompactSupport C)
    (hCU : tsupport C ⊆ U) (hδ : ContinuousOn δ U) :
    let Ft : Plane → E := fun z ↦ F (t,z)
    let J (z : ℝ × Plane) := Real.sqrt (chartMetric F frame z).det
    let w (z : ℝ × Plane) := eckerCutoff 2 R tRef (F z) z.1 * backwardGaussian 2 T (F z) z.1
    let A (s : ℝ) (z : Plane) := eckerCutoff 2 R tRef (F (s,z)) s *
      (backwardGaussian 2 T (F (s,z)) s * J (s,z))
    let Y : E → E := eckerGaussianFlux 2 R tRef T t
    (∀ s ∈ I, Integrable (fun z ↦ C z * A s z) volume) ∧
    Integrable (fun z ↦ C z * deriv (fun s ↦ A s z) t) volume ∧
    Integrable (fun z ↦ C z * (surfaceDensity Ft frame z * (w (t,z) * δ z))) volume ∧
    Integrable (fun z ↦ C z * (surfaceDensity Ft frame z *
      (chartTangentDivergence Ft frame (Y ∘ Ft) z +
        ⟪chartMeanCurvatureVector Ft frame z, Y (Ft z)⟫_ℝ))) volume := by
  dsimp only
  let Ft : Plane → E := fun z ↦ F (t,z)
  let J (z : ℝ × Plane) := Real.sqrt (chartMetric F frame z).det
  let w (z : ℝ × Plane) := eckerCutoff 2 R tRef (F z) z.1 * backwardGaussian 2 T (F z) z.1
  let A (s : ℝ) (z : Plane) := eckerCutoff 2 R tRef (F (s,z)) s *
    (backwardGaussian 2 T (F (s,z)) s * J (s,z))
  let Y : E → E := eckerGaussianFlux 2 R tRef T t
  have hIU : IsOpen (I ×ˢ U) := hI.prod hU
  have hS (s : ℝ) (hs : s ∈ I) : MapsTo (Prod.mk s) U (I ×ˢ U) :=
    fun _ hz ↦ ⟨hs,hz⟩
  have hJ : ContDiffOn ℝ 1 J (I ×ˢ U) :=
    contDiffOn_vector_chart_area_density frame hIU hF hFrame
  have hw : ContDiffOn ℝ 1 w (I ×ˢ U) := by
    intro z hz
    have hFz : ContDiffAt ℝ 1 F z := ((hF z hz).contDiffAt (hIU.mem_nhds hz)).of_le (by norm_num)
    exact ((contDiffAt_eckerGaussianWeight (E := E) 2 R tRef T (z := (F z,z.1))
      (hBefore z.1 hz.1)).comp z (hFz.prodMk contDiffAt_fst)).contDiffWithinAt
  let a : ℝ × Plane → ℝ := fun z ↦ A z.1 z.2
  have ha : ContDiffOn ℝ 1 a (I ×ˢ U) := by
    simpa only [a, A, w, mul_assoc] using hw.mul hJ
  have hMass (s : ℝ) (hs : s ∈ I) : Integrable (fun z ↦ C z * A s z) volume := by
    have hAs : ContinuousOn (A s) U := by
      change ContinuousOn (a ∘ Prod.mk s) U
      exact ha.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (hS s hs)
    exact integrable_mul_of_compact_in_open hU hC hCc hCU hAs
  have hDerCont : ContinuousOn (fun z ↦ deriv (fun s ↦ A s z) t) U := by
    have hd := (ha.continuousOn_fderiv_of_isOpen hIU le_rfl).clm_apply
      (continuousOn_const (c := ((1,0) : ℝ × Plane)))
    refine (hd.comp (continuous_const.prodMk continuous_id).continuousOn (hS t ht)).congr ?_
    intro z hz
    have hLine : HasDerivAt (fun s : ℝ ↦ (s,z)) (1,0) t := by
      simpa using (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    have := ((ha (t,z) ⟨ht,hz⟩).contDiffAt (hIU.mem_nhds ⟨ht,hz⟩)).differentiableAt
      (by norm_num)
    have hA := this.hasFDerivAt.comp_hasDerivAt t hLine
    change HasDerivAt (fun s ↦ A s z) _ t at hA
    exact hA.deriv
  have hDensity : ContinuousOn (surfaceDensity Ft frame) U := by
    refine (hJ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (hS t ht)).congr ?_
    intro z hz
    exact (chartArea_eq_surfaceDensity_spatial_slice frame
      (((hF (t,z) ⟨ht,hz⟩).contDiffAt (hIU.mem_nhds ⟨ht,hz⟩)).differentiableAt (by norm_num))).symm
  have hDiss : ContinuousOn (fun z ↦ surfaceDensity Ft frame z * (w (t,z) * δ z)) U :=
    hDensity.mul ((hw.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (hS t ht)).mul hδ)
  have hFt : ContDiffOn ℝ 2 Ft U := hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn (hS t ht)
  have hY : ContDiffOn ℝ 1 (Y ∘ Ft) U :=
    (contDiff_eckerGaussianFlux 2 R tRef T t).comp_contDiffOn (hFt.of_le (by norm_num))
  have hMean : ContinuousOn (fun z ↦ chartMeanCurvatureVector Ft frame z) U := by
    have hd := (hF.continuousOn_fderiv_of_isOpen hIU (by norm_num : (1 : ℕ∞ω) ≤ 2)).clm_apply
      (continuousOn_const (c := ((1,0) : ℝ × Plane)))
    exact (hd.comp (continuous_const.prodMk continuous_id).continuousOn (hS t ht)).congr
      (fun z hz ↦ (hFlow z hz).symm)
  have hDiv : ContinuousOn (chartTangentDivergence Ft frame (Y ∘ Ft)) U := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    have hFz := (hFt z hz).contDiffAt (hU.mem_nhds hz)
    have hYz := (hY z hz).contDiffAt (hU.mem_nhds hz)
    have hv (i : Fin 2) : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ Ft y (frame i)) z :=
      (hFz.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have he : LinearIndependent ℝ (fun i ↦ fderiv ℝ Ft z (frame i)) := by
      simpa only [Ft, fderiv_slice_apply (((hF (t,z) ⟨ht,hz⟩).contDiffAt
        (hIU.mem_nhds ⟨ht,hz⟩)).differentiableAt (by norm_num))] using hFrame (t,z) ⟨ht,hz⟩
    have hTerm (i : Fin 2) : ContinuousAt (fun y ↦
        ⟪dualTangent (fun j ↦ fderiv ℝ Ft y (frame j)) i, fderiv ℝ (Y ∘ Ft) y (frame i)⟫_ℝ) z :=
      ((contDiffAt_dualTangent hv he i).continuousAt).inner
        ((hYz.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)
    change ContinuousAt (fun y ↦ chartTangentDivergence Ft frame (Y ∘ Ft) y) z
    simp only [chartTangentDivergence, Fin.sum_univ_two]
    exact (hTerm 0).add (hTerm 1)
  have hFlux : ContinuousOn (fun z ↦ surfaceDensity Ft frame z *
      (chartTangentDivergence Ft frame (Y ∘ Ft) z +
        ⟪chartMeanCurvatureVector Ft frame z, Y (Ft z)⟫_ℝ)) U :=
    hDensity.mul (hDiv.add (hMean.inner hY.continuousOn))
  exact ⟨hMass, integrable_mul_of_compact_in_open hU hC hCc hCU hDerCont,
    integrable_mul_of_compact_in_open hU hC hCc hCU hDiss,
    integrable_mul_of_compact_in_open hU hC hCc hCU hFlux⟩

omit [FiniteDimensional ℝ E] in
private theorem continuous_localGaussianWeight_of_continuous {M : Type*} [TopologicalSpace M]
    (k : ℕ) (R tRef T t : ℝ) (ht : t < T) {F : M → E} (hF : Continuous F) :
    Continuous (fun x ↦ eckerCutoff k R tRef (F x) t * backwardGaussian k T (F x) t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hAt : ContinuousAt (fun y : M ↦ (F y,t)) x :=
    hF.continuousAt.prodMk continuousAt_const
  have hh := (contDiffAt_eckerGaussianWeight k R tRef T (z := (F x,t)) ht).continuousAt.comp
    (f := fun y : M ↦ (F y,t)) hAt
  exact hh

omit [FiniteDimensional ℝ E] in
/-- The localized flux vanishes wherever the Gaussian weight multiplied
by its spatial cutoff vanishes. -/
public theorem support_eckerGaussianFlux_subset_weight {M : Type*} (F : M → E)
    (k : ℕ) (R tRef T t : ℝ) (ht : t < T) :
    support (fun x ↦ eckerGaussianFlux k R tRef T t (F x)) ⊆ support
      (fun x ↦ eckerCutoff k R tRef (F x) t * backwardGaussian k T (F x) t) := by
  intro x hx hZero
  have hφ : eckerCutoff k R tRef (F x) t = 0 :=
    (mul_eq_zero.mp hZero).resolve_right (backwardGaussian_pos k ht (F x)).ne'
  have hQ : max 0 (eckerCutoffArgument k R tRef (F x) t) = 0 := by
    by_contra h
    exact pow_ne_zero 3 h hφ
  exact hx (by simp [eckerGaussianFlux, eckerCutoffGradient, hφ, hQ])

/-- For a compact material partition, the localized Gaussian mass has a
derivative bounded above by minus the weighted normal shrinker defect.
Coordinate weights are the actual zero extensions of the material weights.
The measures have the actual Gram chart restrictions; continuity of the
given material defect and its chart formula are the compatibility inputs. -/
public theorem hasDerivAt_localGaussian_gramArea_nonpos_of_compact_partition
    {M κ : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [Fintype κ]
    (μ : ℝ → Measure M) (F : ℝ × M → E)
    (a : ℕ → OpenPartialHomeomorph M Plane) (p : ℕ → Plane → M)
    (hp : ∀ j, Measurable (p j)) (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (ha : ∀ j l, ContDiffOn ℝ 1 ((a j).symm.trans (a l)) ((a j).symm.trans (a l)).source)
    (j : κ → ℕ) (χ : κ → M → ℝ)
    (hχ : ∀ i, Continuous (χ i)) (hχ₀ : ∀ i x, 0 ≤ χ i x)
    (hχComp : ∀ i, HasCompactSupport (χ i))
    (hχSupp : ∀ i, tsupport (χ i) ⊆ (a (j i)).source)
    (hχD : ∀ i l, ContDiffOn ℝ 1 (χ i ∘ p l) (a l).target)
    {I : Set ℝ} (hI : IsOpen I) {t R tRef T : ℝ} (ht : t ∈ I) (hBefore : ∀ s ∈ I, s < T)
    (hFcont : ContinuousOn F (I ×ˢ univ)) (δ : M → ℝ) (hδ : Continuous δ) :
    let f (l : ℕ) (z : ℝ × Plane) := F (z.1, p l z.2)
    let Ft (x : M) := F (t,x)
    let Y (x : M) := eckerGaussianFlux 2 R tRef T t (Ft x)
    let w (s : ℝ) (x : M) := eckerCutoff 2 R tRef (F (s,x)) s * backwardGaussian 2 T (F (s,x)) s
    let L (l : ℕ) (z : Plane) := Submodule.span ℝ (range
      (fun i ↦ fderiv ℝ (fun u ↦ f l (t,u)) z (frame i)))
    (∀ l, ContDiffOn ℝ 2 (f l) (I ×ˢ (a l).target)) →
    (∀ l z, z ∈ I ×ˢ (a l).target →
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (f l) z (0, frame i))) →
    (∀ l z, z ∈ I ×ˢ (a l).target →
      fderiv ℝ (f l) z (1,0) = chartMeanCurvatureVector (fun u ↦ f l (z.1,u)) frame z.2) →
    (∀ s ∈ I, ∀ l, (μ s).restrict (a l).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ f l (s,z)) (a l).target)).map (p l)) →
    (∀ s ∈ I, ∀ x ∈ support (w s), ∑ i, χ i x = 1) →
    (support Y ⊆ ⋃ l, (a l).source) →
    (∀ x ∈ support Y, (fun u ↦ ∑ i, χ i u) =ᶠ[𝓝 x] fun _ ↦ 1) →
    (∀ l z, z ∈ (a l).target → δ (p l z) =
      ‖chartMeanCurvatureVector (fun u ↦ f l (t,u)) frame z +
        (2 * (T - t))⁻¹ • (L l z)ᗮ.starProjection (f l (t,z))‖ ^ 2) →
    ∃ derivative : ℝ, HasDerivAt (fun s ↦ ∫ x, w s x ∂μ s) derivative t ∧
      derivative ≤ -(∫ x, w t x * δ x ∂μ t) := by
  intro f Ft Y w L hF hFrame hFlow hμ hOne hCover hOneY hδChart
  let C (i : κ) := materialChartCutoff (a (j i)) (χ i)
  have hC (i : κ) : ContDiff ℝ 1 (C i) :=
    contDiff_materialChartCutoff (a (j i)) (χ i) (hχComp i) (hχSupp i)
      ((hχD i (j i)).congr fun z hz ↦ congrArg (χ i) (hInv (j i) hz).symm)
  have hCc (i : κ) : HasCompactSupport (C i) :=
    hasCompactSupport_materialChartCutoff (a (j i)) (χ i) (hχComp i) (hχSupp i)
  have hCU (i : κ) : tsupport (C i) ⊆ (a (j i)).target := by
    obtain ⟨_, h₁, h₂⟩ := materialChartCutoff_support (a (j i)) (χ i) (hχComp i) (hχSupp i)
    exact h₁.trans h₂
  have hCEq (i : κ) : EqOn (C i) (χ i ∘ p (j i)) (a (j i)).target := by
    intro z hz
    rw [show C i z = χ i ((a (j i)).symm z) from materialChartCutoff_apply_of_mem_target _ _ hz]
    exact congrArg (χ i) (hInv (j i) hz).symm
  have hFs (s : ℝ) (hs : s ∈ I) : Continuous (fun x ↦ F (s,x)) := by
    exact continuousOn_univ.mp (hFcont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ ↦ ⟨hs, trivial⟩))
  have hY : Continuous Y := (contDiff_eckerGaussianFlux 2 R tRef T t).continuous.comp (hFs t ht)
  have hw (s : ℝ) (hs : s ∈ I) : Measurable (w s) :=
    (continuous_localGaussianWeight_of_continuous 2 R tRef T s (hBefore s hs) (hFs s hs)).measurable
  have hFt (l : ℕ) : ContDiffOn ℝ 2 (Ft ∘ p l) (a l).target :=
    (hF l).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz ↦ ⟨ht,hz⟩)
  have hFrame' (l : ℕ) (z : Plane) (hz : z ∈ (a l).target) :
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (Ft ∘ p l) z (frame i)) := by
    have h := ((hF l (t,z) ⟨ht,hz⟩).contDiffAt
      ((hI.prod (a l).open_target).mem_nhds ⟨ht,hz⟩)).differentiableAt (by norm_num)
    change LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun y ↦ f l (t,y)) z (frame i))
    simpa only [fderiv_slice_apply h] using hFrame l (t,z) ⟨ht,hz⟩
  have hSpan : Submodule.span ℝ (range (frame : Fin 2 → Plane)) = ⊤ := by
    have hb : (frame : Fin 2 → Plane) = ⇑(Module.Basis.finTwoProd ℝ) := by
      funext i
      fin_cases i <;> simp
    rw [hb, (Module.Basis.finTwoProd ℝ).span_eq]
  have hImm (l : ℕ) (z : Plane) (hz : z ∈ (a l).target) :
      Injective (fderiv ℝ (Ft ∘ p l) z) :=
    LinearMap.injective_of_linearIndependent (f := (fderiv ℝ (Ft ∘ p l) z).toLinearMap)
      hSpan (hFrame' l z hz)
  have hB (i : κ) := continuous_and_integrable_materialPartitionFlux_of_compact_support
    (a (j i)) (p (j i)) (hInv (j i)) Ft Y (χ i) hY (hFt (j i)) (hFrame' (j i))
      (hχD i (j i)) (hχSupp i) (hχComp i)
  have hδp (l : ℕ) : ContinuousOn (δ ∘ p l) (a l).target :=
    hδ.comp_continuousOn ((a l).symm.continuousOn.congr (hInv l))
  have hInt (i : κ) := integrable_localGaussian_chart_terms (R := R) (tRef := tRef)
    hI (a (j i)).open_target ht hBefore (hF (j i)) (hFrame (j i))
    (fun z hz ↦ hFlow (j i) (t,z) ⟨ht,hz⟩)
    (hC i).continuous (hCc i) (hCU i) (hδp (j i))
  refine hasDerivAt_localGaussian_gramArea_nonpos_of_partition μ F a p hp hInv ha j χ C
    (fun i ↦ (hχ i).measurable) (fun i l ↦ (hχD i l).differentiableOn one_ne_zero) hχSupp
    hC (fun i ↦ materialChartCutoff_nonneg _ _ (hχ₀ i)) hCc hCU hCEq hI ht hBefore δ hδ.measurable
    hF hFrame hFlow hImm hμ hw hOne hCover hOneY (fun i ↦ (hB i).1.measurable) hδChart
    (fun s hs i ↦ (hInt i).1 s hs) (fun i ↦ (hInt i).2.1) ?_
    (fun i ↦ (hInt i).2.2.2) (fun i ↦ (hB i).2)
  intro i
  refine (integrable_congr (ae_of_all _ fun z ↦ ?_)).mp (hInt i).2.2.1
  by_cases hz : z ∈ (a (j i)).target
  · rw [show (δ ∘ p (j i)) z = _ from hδChart (j i) z hz]
  · have hZero : C i z = 0 :=
      materialChartCutoff_apply_of_notMem_target _ _ hz
    simp [hZero]

/-- A single compact material partition gives the localized mass
differential inequality on the whole open time window. The material normal
defect is constructed from the compatible atlas; it is jointly continuous
and agrees with the normal shrinker defect in every chart. -/
public theorem exists_materialDefect_and_localGaussian_deriv_le_of_compact_partition
    {M κ : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [Fintype κ]
    (μ : ℝ → Measure M) (F : ℝ × M → E)
    (a : ℕ → OpenPartialHomeomorph M Plane) (p : ℕ → Plane → M)
    (hp : ∀ j, Measurable (p j)) (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (ha : ∀ j l, ContDiffOn ℝ 1 ((a j).symm.trans (a l)) ((a j).symm.trans (a l)).source)
    (hCover : ∀ x, ∃ l, x ∈ (a l).source)
    (j : κ → ℕ) (χ : κ → M → ℝ)
    (hχ : ∀ i, Continuous (χ i)) (hχ₀ : ∀ i x, 0 ≤ χ i x)
    (hχComp : ∀ i, HasCompactSupport (χ i))
    (hχSupp : ∀ i, tsupport (χ i) ⊆ (a (j i)).source)
    (hχD : ∀ i l, ContDiffOn ℝ 1 (χ i ∘ p l) (a l).target)
    {I : Set ℝ} (hI : IsOpen I) {R tRef T : ℝ} (hBefore : ∀ s ∈ I, s < T)
    (hFcont : ContinuousOn F (I ×ˢ univ)) :
    let f (l : ℕ) (z : ℝ × Plane) := F (z.1, p l z.2)
    let w (s : ℝ) (x : M) := eckerCutoff 2 R tRef (F (s,x)) s * backwardGaussian 2 T (F (s,x)) s
    let L (l : ℕ) (t : ℝ) (z : Plane) := Submodule.span ℝ (range
      (fun i ↦ fderiv ℝ (fun u ↦ f l (t,u)) z (frame i)))
    (∀ l, ContDiffOn ℝ 2 (f l) (I ×ˢ (a l).target)) →
    (∀ l z, z ∈ I ×ˢ (a l).target →
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (f l) z (0, frame i))) →
    (∀ l z, z ∈ I ×ˢ (a l).target →
      fderiv ℝ (f l) z (1,0) = chartMeanCurvatureVector (fun u ↦ f l (z.1,u)) frame z.2) →
    (∀ s ∈ I, ∀ l, (μ s).restrict (a l).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ f l (s,z)) (a l).target)).map (p l)) →
    (∀ s ∈ I, ∀ x ∈ support (w s), ∑ i, χ i x = 1) →
    ∃ δ : ℝ × M → ℝ, ContinuousOn δ (I ×ˢ univ) ∧ (∀ z, 0 ≤ δ z) ∧
      (∀ l t, t ∈ I → ∀ z ∈ (a l).target, δ (t,p l z) =
        ‖chartMeanCurvatureVector (fun u ↦ f l (t,u)) frame z +
          (2 * (T - t))⁻¹ • (L l t z)ᗮ.starProjection (f l (t,z))‖ ^ 2) ∧
      ∀ t ∈ I, ∃ derivative : ℝ, HasDerivAt (fun s ↦ ∫ x, w s x ∂μ s) derivative t ∧
        derivative ≤ -(∫ x, w t x * δ (t,x) ∂μ t) := by
  intro f w L hF hFrame hFlow hμ hOne
  obtain ⟨δ, hδ, hδslice, hδ₀, hδChart⟩ :=
    exists_materialSquaredDefect hI hBefore a p hInv ha hCover F (0 : E) hF hFrame hFlow
  have hDefect (l : ℕ) (t : ℝ) (ht : t ∈ I) (z : Plane) (hz : z ∈ (a l).target) :
      δ (t,p l z) = ‖chartMeanCurvatureVector (fun u ↦ f l (t,u)) frame z +
        (2 * (T - t))⁻¹ • (L l t z)ᗮ.starProjection (f l (t,z))‖ ^ 2 := by
    simpa only [sub_zero] using hδChart l t ht z hz
  refine ⟨δ,hδ,hδ₀,hDefect,?_⟩
  intro t ht
  have hFt : Continuous (fun x ↦ F (t,x)) :=
    continuousOn_univ.mp (hFcont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ ↦ ⟨ht, trivial⟩))
  have hOpen : IsOpen (support (w t)) :=
    isOpen_ne_fun (continuous_localGaussianWeight_of_continuous 2 R tRef T t (hBefore t ht) hFt)
      continuous_const
  have hSupp := support_eckerGaussianFlux_subset_weight (fun x ↦ F (t,x)) 2 R tRef T t (hBefore t ht)
  exact hasDerivAt_localGaussian_gramArea_nonpos_of_compact_partition μ F a p hp hInv ha
    j χ hχ hχ₀ hχComp hχSupp hχD hI ht hBefore hFcont (fun x ↦ δ (t,x)) (hδslice t ht)
      hF hFrame hFlow hμ hOne (fun x _ ↦ mem_iUnion.mpr (hCover x))
      (fun x hx ↦ (hOpen.eventually_mem (hSupp hx)).mono (hOne t ht)) (fun l z hz ↦ hDefect l t ht z hz)

end LeanGeometry.Ilmanen1995
