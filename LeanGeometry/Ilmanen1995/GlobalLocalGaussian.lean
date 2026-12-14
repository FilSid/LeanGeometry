module

public import LeanGeometry.Ilmanen1995.LocalGaussianChart
public import LeanGeometry.Ilmanen1995.PartitionFlux
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-! # Localized Gaussian monotonicity on a finitely covered material region

The area measures are identified on every chart with the actual Gram
densities. All partition and normal-defect data are expressed in material
coordinates or in the corresponding plane chart.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Huisken1990 MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E κ : Type*} [TopologicalSpace M] [MeasurableSpace M] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Differentiate the localized Gaussian mass on a material region covered
by a finite smooth partition and sum the chart estimates. The partition
fluxes cancel on overlaps. The squared normal defect is identified with its
actual chart formula, and all real integral hypotheses are explicit. -/
public theorem hasDerivAt_localGaussian_gramArea_nonpos_of_partition
    (μ : ℝ → Measure M) (F : ℝ × M → E)
    (a : ℕ → OpenPartialHomeomorph M Plane) (p : ℕ → Plane → M)
    (hp : ∀ j, Measurable (p j)) (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (ha : ∀ j l, ContDiffOn ℝ 1 ((a j).symm.trans (a l)) ((a j).symm.trans (a l)).source)
    (j : κ → ℕ) (χ : κ → M → ℝ) (C : κ → Plane → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hχD : ∀ i l, DifferentiableOn ℝ (χ i ∘ p l) (a l).target)
    (hχSupp : ∀ i, tsupport (χ i) ⊆ (a (j i)).source)
    (hC : ∀ i, ContDiff ℝ 1 (C i)) (hC₀ : ∀ i z, 0 ≤ C i z)
    (hCc : ∀ i, HasCompactSupport (C i)) (hCU : ∀ i, tsupport (C i) ⊆ (a (j i)).target)
    (hCEq : ∀ i, EqOn (C i) (χ i ∘ p (j i)) (a (j i)).target)
    {I : Set ℝ} (hI : IsOpen I) {t R tRef T : ℝ} (ht : t ∈ I) (hBefore : ∀ s ∈ I, s < T)
    (δ : M → ℝ) (hδ : Measurable δ) :
    let f (l : ℕ) (z : ℝ × Plane) := F (z.1, p l z.2)
    let Ft (x : M) := F (t,x)
    let Y (x : M) := eckerGaussianFlux 2 R tRef T t (Ft x)
    let w (s : ℝ) (x : M) := eckerCutoff 2 R tRef (F (s,x)) s * backwardGaussian 2 T (F (s,x)) s
    let d (x : M) := w t x * δ x
    let J (l : ℕ) (s : ℝ) (z : Plane) := surfaceDensity (fun u ↦ f l (s,u)) frame z
    let A (l : ℕ) (s : ℝ) (z : Plane) := eckerCutoff 2 R tRef (f l (s,z)) s *
      (backwardGaussian 2 T (f l (s,z)) s * Real.sqrt (chartMetric (f l) frame (s,z)).det)
    let Z (l : ℕ) (z : Plane) := chartMeanCurvatureVector (fun u ↦ f l (t,u)) frame z
    let L (l : ℕ) (z : Plane) := Submodule.span ℝ (range
      (fun i ↦ fderiv ℝ (fun u ↦ f l (t,u)) z (frame i)))
    let V (l : ℕ) (z : Plane) := ‖Z l z + (2 * (T - t))⁻¹ • (L l z)ᗮ.starProjection (f l (t,z))‖ ^ 2
    let P (i : κ) (z : Plane) := C i z * (J (j i) t z *
      (chartTangentDivergence (fun u ↦ f (j i) (t,u)) frame (Y ∘ p (j i)) z +
        ⟪Z (j i) z, Y (p (j i) z)⟫_ℝ))
    let B (i : κ) (z : Plane) := (a (j i)).target.indicator (fun u ↦
      ⟪chartGradient (Ft ∘ p (j i)) frame (χ i ∘ p (j i)) u, Y (p (j i) u)⟫_ℝ *
        J (j i) t u) z
    (∀ l, ContDiffOn ℝ 2 (f l) (I ×ˢ (a l).target)) →
    (∀ l z, z ∈ I ×ˢ (a l).target →
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (f l) z (0, frame i))) →
    (∀ l z, z ∈ I ×ˢ (a l).target →
      fderiv ℝ (f l) z (1,0) = chartMeanCurvatureVector (fun u ↦ f l (z.1,u)) frame z.2) →
    (∀ l z, z ∈ (a l).target → Injective (fderiv ℝ (Ft ∘ p l) z)) →
    (∀ s ∈ I, ∀ l, (μ s).restrict (a l).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ f l (s,z)) (a l).target)).map (p l)) →
    (∀ s ∈ I, Measurable (w s)) →
    (∀ s ∈ I, ∀ x ∈ support (w s), ∑ i, χ i x = 1) →
    (support Y ⊆ ⋃ l, (a l).source) →
    (∀ x ∈ support Y, (fun u ↦ ∑ i, χ i u) =ᶠ[𝓝 x] fun _ ↦ 1) →
    (∀ i, Measurable (materialPartitionFlux (a (j i)) (p (j i)) Ft Y (χ i))) →
    (∀ l z, z ∈ (a l).target → δ (p l z) = V l z) →
    (∀ s ∈ I, ∀ i, Integrable (fun z ↦ C i z * A (j i) s z) volume) →
    (∀ i, Integrable (fun z ↦ C i z * deriv (fun s ↦ A (j i) s z) t) volume) →
    (∀ i, Integrable (fun z ↦ C i z * (J (j i) t z *
      (eckerCutoff 2 R tRef (f (j i) (t,z)) t *
        backwardGaussian 2 T (f (j i) (t,z)) t * V (j i) z))) volume) →
    (∀ i, Integrable (P i) volume) → (∀ i, Integrable (B i) volume) →
    ∃ derivative : ℝ, HasDerivAt (fun s ↦ ∫ x, w s x ∂μ s) derivative t ∧
      derivative ≤ -(∫ x, d x ∂μ t) := by
  intro f Ft Y w d J A Z L V P B hF hFrame hFlow hImm hμ hw hOne hCover hOneY hBMeas
    hδChart hIntMass hIntDer hIntD hIntP hIntB
  let _ : (volume : Measure Plane).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let D (i : κ) (z : Plane) := C i z * (J (j i) t z *
    (eckerCutoff 2 R tRef (f (j i) (t,z)) t *
      backwardGaussian 2 T (f (j i) (t,z)) t * V (j i) z))
  let CFlux (i : κ) (z : Plane) := J (j i) t z *
    ⟪chartGradient (Ft ∘ p (j i)) frame (C i) z, Y (p (j i) z)⟫_ℝ
  have hSlice (s : ℝ) (hs : s ∈ I) (l : ℕ) :
      ContDiffOn ℝ 1 ((fun x ↦ F (s,x)) ∘ p l) (a l).target := by
    exact ((hF l).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz ↦ ⟨hs,hz⟩)
  have hCZero (i : κ) (z : Plane) (hz : z ∉ (a (j i)).target) : C i z = 0 :=
    notMem_support.mp (fun h ↦ hz (hCU i (subset_tsupport (C i) h)))
  have hCoordM (s : ℝ) (hs : s ∈ I) (i : κ) :
      (a (j i)).target.indicator (fun z ↦ χ i (p (j i) z) * (w s (p (j i) z) * J (j i) s z)) =
        (fun z ↦ C i z * A (j i) s z) := by
    funext z
    by_cases hz : z ∈ (a (j i)).target
    · have hFz := ((hF (j i) (s,z) ⟨hs,hz⟩).contDiffAt
        ((hI.prod (a (j i)).open_target).mem_nhds ⟨hs,hz⟩)).differentiableAt (by norm_num)
      have hJ : Real.sqrt (chartMetric (f (j i)) frame (s,z)).det = J (j i) s z :=
        chartArea_eq_surfaceDensity_spatial_slice frame hFz
      rw [indicator_of_mem hz, hCEq i hz]
      dsimp only [w, A]
      change _ = _ * (_ * (_ * Real.sqrt (chartMetric (f (j i)) frame (s,z)).det))
      rw [hJ]
      simp only [f, Function.comp_apply]
      ring
    · rw [indicator_of_notMem hz]
      simp only [hCZero i z hz, zero_mul]
  have hCoordD (i : κ) :
      (a (j i)).target.indicator (fun z ↦ χ i (p (j i) z) * (d (p (j i) z) * J (j i) t z)) = D i := by
    funext z
    by_cases hz : z ∈ (a (j i)).target
    · rw [indicator_of_mem hz]
      dsimp only [d, w, D]
      rw [hCEq i hz]
      rw [hδChart (j i) z hz]
      simp only [f, Function.comp_apply]
      ring
    · rw [indicator_of_notMem hz]
      simp only [D, hCZero i z hz, zero_mul]
  have hCoordB (i : κ) : CFlux i = B i := by
    funext z
    by_cases hz : z ∈ (a (j i)).target
    · have heq : C i =ᶠ[𝓝 z] χ i ∘ p (j i) :=
        ((a (j i)).open_target.eventually_mem hz).mono (hCEq i)
      dsimp only [CFlux, B]
      rw [indicator_of_mem hz, chartGradient, chartGradient, heq.fderiv_eq (𝕜 := ℝ), mul_comm]
    · have hn : z ∉ tsupport (C i) := fun h ↦ hz (hCU i h)
      have heq : C i =ᶠ[𝓝 z] (fun _ ↦ (0 : ℝ)) :=
        ((isClosed_tsupport (C i)).isOpen_compl.eventually_mem hn).mono (fun u hu ↦
          notMem_support.mp (fun h ↦ hu (subset_tsupport (C i) h)))
      dsimp only [CFlux, B]
      simp only [indicator_of_notMem hz, chartGradient, heq.fderiv_eq (𝕜 := ℝ),
        fderiv_const_apply, zero_apply, zero_smul, Finset.sum_const_zero, inner_zero_left, mul_zero]
  have hMass (s : ℝ) (hs : s ∈ I) :
      (∫ x, w s x ∂μ s) = ∑ i, ∫ z, C i z * A (j i) s z := by
    have h := integral_gramArea_eq_sum_partition (μ s) a p hp (fun x ↦ F (s,x))
      (hSlice s hs) (hμ s hs) j χ hχ (fun i ↦ (subset_tsupport (χ i)).trans (hχSupp i))
      (w s) (hw s hs) (hOne s hs) (fun i ↦ hCoordM s hs i ▸ hIntMass s hs i)
    exact h.2.trans (Finset.sum_congr rfl fun i _ ↦ congrArg (fun v : Plane → ℝ ↦ ∫ z, v z) (hCoordM s hs i))
  have hDiss : (∫ x, d x ∂μ t) = ∑ i, ∫ z, D i z := by
    have h := integral_gramArea_eq_sum_partition (μ t) a p hp Ft
      (hSlice t ht) (hμ t ht) j χ hχ (fun i ↦ (subset_tsupport (χ i)).trans (hχSupp i))
      d ((hw t ht).mul hδ) (fun x hx ↦ hOne t ht x (left_ne_zero_of_mul hx))
      (fun i ↦ hCoordD i ▸ hIntD i)
    exact h.2.trans (Finset.sum_congr rfl fun i _ ↦ congrArg (fun v : Plane → ℝ ↦ ∫ z, v z) (hCoordD i))
  have hCancel : (∑ i, ∫ z, CFlux i z) = 0 := by
    simp_rw [hCoordB]
    exact sum_integral_gramArea_partitionFlux_eq_zero (μ t) a p hp hInv ha Ft Y j χ
      (hSlice t ht) (hμ t ht) hImm hχD hχSupp hCover hOneY hBMeas hIntB
  have hDer (i : κ) : HasDerivAt
      (fun s ↦ ∫ z, C i z * A (j i) s z)
      (∫ z, C i z * deriv (fun s ↦ A (j i) s z) t) t :=
    hasDerivAt_integral_localGaussian_chartArea volume frame R tRef T
      hI (a (j i)).open_target ht hBefore (hF (j i)) (hFrame (j i)) (hFlow (j i))
      (hC i).continuous (hCc i) (hCU i)
  have hLe (i : κ) : (∫ z, C i z * deriv (fun s ↦ A (j i) s z) t) ≤
      -(∫ z, CFlux i z) - (∫ z, D i z) :=
    integral_deriv_localGaussian_chartArea_le volume frame R tRef (hBefore t ht)
      (a (j i)).open_target (fun z hz ↦ (hF (j i) (t,z) ⟨ht,hz⟩).contDiffAt
        ((hI.prod (a (j i)).open_target).mem_nhds ⟨ht,hz⟩))
      (fun z hz ↦ hFrame (j i) (t,z) ⟨ht,hz⟩) (fun z hz ↦ hFlow (j i) (t,z) ⟨ht,hz⟩)
      (hC i) (hC₀ i) (hCc i) (hCU i) (hIntDer i) (hIntD i) (hIntP i)
  refine ⟨_, (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hDer i)).congr_of_eventuallyEq
    ((hI.eventually_mem ht).mono hMass), ?_⟩
  rw [hDiss]
  refine (Finset.sum_le_sum fun i _ ↦ hLe i).trans_eq ?_
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, hCancel, neg_zero, zero_sub]

end LeanGeometry.Ilmanen1995
