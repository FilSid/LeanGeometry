module

public import LeanGeometry.Ilmanen1995.MaterialMeasureKernel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Integration with a finite material partition

The canonical Gram measure restricts to the corresponding chart measure.
Local cutoff products can therefore be integrated in the original chart,
including their signs and their material multiplicities.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal Topology
open Huisken1990 (surfaceDensity)

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A test function supported in a material chart has the same integrability
and real integral as its zero-extended coordinate product with the Gram
density. The chart extension outside its target does not enter the integral. -/
public theorem integrable_and_integral_gramArea_chart {μ : Measure M}
    (a : OpenPartialHomeomorph M Plane) (p : Plane → M) (hp : Measurable p)
    (F : M → E) (hF : ContDiffOn ℝ 1 (F ∘ p) a.target)
    (hμ : μ.restrict a.source = (volume.withDensity (coareaAreaDensity (F ∘ p) a.target)).map p)
    (w : M → ℝ) (hw : Measurable w) (hSupport : support w ⊆ a.source) :
    let Q := a.target.indicator (fun z ↦ w (p z) * surfaceDensity (F ∘ p) frame z)
    (Integrable w μ ↔ Integrable Q volume) ∧
      (∫ x, w x ∂μ) = ∫ z, Q z := by
  let d := coareaAreaDensity (F ∘ p) a.target
  let Q := a.target.indicator (fun z ↦ w (p z) * surfaceDensity (F ∘ p) frame z)
  have hd : Measurable d := measurable_coareaAreaDensity a.open_target hF
  have hfin : ∀ᵐ z ∂(volume : Measure Plane), d z < ⊤ := Eventually.of_forall fun z ↦ by
    by_cases hz : z ∈ a.target
    · simp only [d, coareaAreaDensity, indicator_of_mem hz, ENNReal.ofReal_lt_top]
    · simp only [d, coareaAreaDensity, indicator_of_notMem hz, ENNReal.zero_lt_top]
  have hQ : (fun z ↦ (d z).toReal • (w ∘ p) z) = Q := by
    funext z
    by_cases hz : z ∈ a.target
    · have hpos : 0 ≤ surfaceDensity (F ∘ p) frame z := Real.sqrt_nonneg _
      simp only [d, Q, coareaAreaDensity, indicator_of_mem hz, ENNReal.toReal_ofReal hpos, smul_eq_mul,
        Function.comp_apply, mul_comm]
    · simp only [d, Q, coareaAreaDensity, indicator_of_notMem hz, ENNReal.toReal_zero, zero_smul]
  have hw₀ (x : M) (hx : x ∉ a.source) : w x = 0 :=
    notMem_support.mp (fun h ↦ hx (hSupport h))
  constructor
  · rw [← integrableOn_iff_integrable_of_support_subset hSupport]
    change Integrable w (μ.restrict a.source) ↔ Integrable Q volume
    rw [hμ, integrable_map_measure hw.aestronglyMeasurable hp.aemeasurable,
      integrable_withDensity_iff_integrable_smul' hd hfin, hQ]
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hw₀]
    change (∫ x, w x ∂μ.restrict a.source) = ∫ z, Q z
    rw [hμ, integral_map hp.aemeasurable hw.aestronglyMeasurable]
    calc
      _ = ∫ z, (d z).toReal • (w ∘ p) z :=
        integral_withDensity_eq_integral_toReal_smul hd hfin (w ∘ p)
      _ = _ := congrArg (fun v : Plane → ℝ ↦ ∫ z, v z) hQ

/-- Integrate a real material function by a finite partition on its support.
The pieces are integrable in the base measure whenever their actual
coordinate density products are integrable. Repeated chart indices are
allowed, as for a partition subordinate to a refinement. -/
public theorem integral_gramArea_eq_sum_partition {κ : Type*} [Fintype κ]
    (μ : Measure M)
    (a : ℕ → OpenPartialHomeomorph M Plane) (p : ℕ → Plane → M) (hp : ∀ i, Measurable (p i))
    (F : M → E) (hF : ∀ i, ContDiffOn ℝ 1 (F ∘ p i) (a i).target)
    (hμ : ∀ i, μ.restrict (a i).source = (volume.withDensity
      (coareaAreaDensity (F ∘ p i) (a i).target)).map (p i))
    (j : κ → ℕ) (χ : κ → M → ℝ) (hχ : ∀ i, Measurable (χ i))
    (hSupp : ∀ i, support (χ i) ⊆ (a (j i)).source)
    (w : M → ℝ) (hw : Measurable w)
    (hOne : ∀ x ∈ support w, ∑ i, χ i x = 1)
    (hInt : ∀ i, Integrable ((a (j i)).target.indicator
      (fun z ↦ χ i (p (j i) z) * (w (p (j i) z) * surfaceDensity (F ∘ p (j i)) frame z))) volume) :
    Integrable w μ ∧
      (∫ x, w x ∂μ) = ∑ i, ∫ z, (a (j i)).target.indicator
        (fun y ↦ χ i (p (j i) y) * (w (p (j i) y) * surfaceDensity (F ∘ p (j i)) frame y)) z := by
  let C (i : κ) (x : M) := χ i x * w x
  let Q (i : κ) := (a (j i)).target.indicator
    (fun z ↦ χ i (p (j i) z) * (w (p (j i) z) * surfaceDensity (F ∘ p (j i)) frame z))
  have hAt (i : κ) : Integrable (C i) μ ∧ (∫ x, C i x ∂μ) = ∫ z, Q i z := by
    have h := integrable_and_integral_gramArea_chart (a (j i)) (p (j i)) (hp (j i))
      F (hF (j i)) (hμ (j i)) (C i) ((hχ i).mul hw)
      (fun _ hx ↦ hSupp i (left_ne_zero_of_mul hx))
    exact ⟨h.1.mpr (by simpa only [C, mul_assoc] using hInt i),
      by simpa only [C, Q, mul_assoc] using h.2⟩
  have hEq : (fun x ↦ ∑ i, C i x) = w := by
    funext x
    change (∑ i, χ i x * w x) = w x
    rw [← Finset.sum_mul]
    by_cases hx : x ∈ support w
    · rw [hOne x hx, one_mul]
    · rw [notMem_support.mp hx, mul_zero]
  constructor
  · rw [← hEq]
    exact integrable_finsetSum _ fun i _ ↦ (hAt i).1
  · calc
      _ = ∫ x, ∑ i, C i x ∂μ := congrArg (fun v : M → ℝ ↦ ∫ x, v x ∂μ) hEq.symm
      _ = ∑ i, ∫ x, C i x ∂μ := integral_finsetSum _ (fun i _ ↦ (hAt i).1)
      _ = _ := Finset.sum_congr rfl fun i _ ↦ (hAt i).2

/-- Glue a finite family of local time derivatives using the actual
time-dependent material area kernel. The partition is fixed in material
coordinates, and covers the support of both the weight and its prescribed
area derivative. The local integrability conditions ensure that the
identity concerns real integrals of the global fields. -/
public theorem exists_hasDerivAt_integral_gramArea_of_partition
    [BorelSpace M] {κ : Type*} [Fintype κ] {I : Set ℝ} (hI : IsOpen I) {t : ℝ} (ht : t ∈ I)
    (a : ℕ → OpenPartialHomeomorph M Plane)
    (ha : ∀ i j, ContDiffOn ℝ 1 ((a i).symm.trans (a j)) ((a i).symm.trans (a j)).source)
    (p : ℕ → Plane → M) (hp : ∀ i, Measurable (p i))
    (hInv : ∀ i, EqOn (p i) (a i).symm (a i).target)
    (F : ℝ × M → E)
    (hF : ∀ i, ContDiffOn ℝ 1 (fun z : ℝ × Plane ↦ F (z.1, p i z.2)) (I ×ˢ (a i).target))
    (j : κ → ℕ) (χ : κ → M → ℝ) (hχ : ∀ i, Measurable (χ i))
    (hSupp : ∀ i, support (χ i) ⊆ (a (j i)).source)
    (w : ℝ → M → ℝ) (hw : ∀ s ∈ I, Measurable (w s))
    (hOne : ∀ s ∈ I, ∀ x ∈ support (w s), ∑ i, χ i x = 1)
    (d : M → ℝ) (hd : Measurable d) (hOneD : ∀ x ∈ support d, ∑ i, χ i x = 1)
    (hInt : ∀ s ∈ I, ∀ i, Integrable ((a (j i)).target.indicator
      (fun z ↦ χ i (p (j i) z) *
        (w s (p (j i) z) * surfaceDensity (fun y ↦ F (s, p (j i) y)) frame z))) volume)
    (hIntD : ∀ i, Integrable ((a (j i)).target.indicator
      (fun z ↦ χ i (p (j i) z) *
        (d (p (j i) z) * surfaceDensity (fun y ↦ F (t, p (j i) y)) frame z))) volume)
    (hLocal : ∀ i, HasDerivAt
      (fun s ↦ ∫ z, (a (j i)).target.indicator (fun y ↦ χ i (p (j i) y) *
        (w s (p (j i) y) * surfaceDensity (fun v ↦ F (s, p (j i) v)) frame y)) z)
      (∫ z, (a (j i)).target.indicator (fun y ↦ χ i (p (j i) y) *
        (d (p (j i) y) * surfaceDensity (fun v ↦ F (t, p (j i) v)) frame y)) z) t) :
    ∃ μ : Kernel ℝ M, IsSFiniteKernel μ ∧
      (∀ s ∈ I, ∀ i, (μ s).restrict (a i).source =
        (volume.withDensity (coareaAreaDensity (fun z ↦ F (s, p i z)) (a i).target)).map (p i)) ∧
      (∀ s ∈ I, Integrable (w s) (μ s)) ∧ Integrable d (μ t) ∧
      HasDerivAt (fun s ↦ ∫ x, w s x ∂μ s) (∫ x, d x ∂μ t) t := by
  obtain ⟨μ, hμFin, hμ⟩ := exists_material_gramArea_kernel_restrict hI a ha p hp hInv F hF
  have hSlice (s : ℝ) (hs : s ∈ I) (i : ℕ) :
      ContDiffOn ℝ 1 (fun z ↦ F (s, p i z)) (a i).target := by
    change ContDiffOn ℝ 1 ((fun z : ℝ × Plane ↦ F (z.1, p i z.2)) ∘ fun z ↦ (s, z)) (a i).target
    exact (hF i).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz ↦ ⟨hs, hz⟩)
  have hMass (s : ℝ) (hs : s ∈ I) :=
    integral_gramArea_eq_sum_partition (μ s) a p hp (fun x ↦ F (s, x))
      (hSlice s hs) (hμ s hs) j χ hχ hSupp (w s) (hw s hs) (hOne s hs) (hInt s hs)
  have hDer :=
    integral_gramArea_eq_sum_partition (μ t) a p hp (fun x ↦ F (t, x))
      (hSlice t ht) (hμ t ht) j χ hχ hSupp d hd hOneD hIntD
  refine ⟨μ, hμFin, hμ, fun s hs ↦ (hMass s hs).1, hDer.1, ?_⟩
  have hSum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hLocal i)
  exact (hSum.congr_of_eventuallyEq
    ((hI.eventually_mem ht).mono fun s hs ↦ (hMass s hs).2)).congr_deriv hDer.2.symm

end LeanGeometry.Ilmanen1995
