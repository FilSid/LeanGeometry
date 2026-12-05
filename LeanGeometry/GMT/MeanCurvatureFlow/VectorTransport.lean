module

public import LeanGeometry.Ilmanen1995.VectorFirstVariation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local weighted transport for a smooth material immersion

For compactly supported chart weights, the derivative is determined by the
actual material velocity, without assuming any curvature flow equation.
The dominated differentiation follows the existing local vector-MCF proof.
-/

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology
open LeanGeometry.Huisken1990 (chartMetric)
open LeanGeometry.Ilmanen1995 (chartTangentDivergence hasDerivAt_chartArea_of_vector_velocity
  contDiffOn_vector_chart_area_density)

namespace LeanGeometry.GMT.MeanCurvatureFlow

variable {ι X E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]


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

/-- Differentiate weighted chart area for an arbitrary actual material velocity. -/
public theorem hasDerivAt_integral_chartArea_of_vector_velocity [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]
    (e : ι → X) {I : Set ℝ} {U : Set X} (hI : IsOpen I) (hU : IsOpen U)
    {t : ℝ} (ht : t ∈ I) {F : ℝ × X → E} (hF : ContDiffOn ℝ 2 F (I ×ˢ U))
    (hFrame : ∀ z ∈ I ×ˢ U, LinearIndependent ℝ (fun i ↦ fderiv ℝ F z (0, e i)))
    {ψ : ℝ × X → ℝ} (hψ : ContDiffOn ℝ 1 ψ (I ×ˢ U))
    {χ : X → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    HasDerivAt
      (fun s ↦ ∫ x, χ x * (ψ (s, x) * Real.sqrt (Huisken1990.chartMetric F e (s, x)).det) ∂μ)
      (∫ x, χ x * ((fderiv ℝ ψ (t, x) (1, 0) +
        ψ (t, x) * chartTangentDivergence (fun y ↦ F (t, y)) e
          (fun y ↦ fderiv ℝ F (t, y) (1, 0)) x) *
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
    have hJ := hasDerivAt_chartArea_of_vector_velocity e hFx (hFrame (t, x) ⟨ht, hxU⟩)
    have hψD : HasDerivAt (fun s : ℝ ↦ ψ (s, x)) (fderiv ℝ ψ (t, x) (1, 0)) t := by
      have hLine : HasDerivAt (fun r : ℝ ↦ (r, x)) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      exact ((hψ.differentiableOn one_ne_zero).differentiableAt
        (hIU.mem_nhds ⟨ht, hxU⟩)).hasFDerivAt.comp_hasDerivAt t hLine
    have hZ := (hTime t ht x).unique ((hψD.fun_mul hJ).const_mul (χ x))
    rw [hZ]
    ring
  · simp only [dA, hχ0 x hx, zero_mul]

end LeanGeometry.GMT.MeanCurvatureFlow
