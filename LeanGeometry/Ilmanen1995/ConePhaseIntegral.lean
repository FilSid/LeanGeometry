module

public import LeanGeometry.Ilmanen1995.ConeBoundarySpeed
public import LeanGeometry.Ilmanen1995.OpenPhaseArclengthIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Radial projection over finitely many once-around material traces -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology NormedSpace
open scoped ContDiff ENNReal InnerProductSpace

local notation "J" => Icc (0 : ℝ) 1
local notation "J°" => Ioo (0 : ℝ) 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem integrable_curve_curvature_speed {γ : ℝ → E}
    (hγ : ∀ t ∈ J, ContDiffAt ℝ 2 γ t) (hv : ∀ t ∈ J, deriv γ t ≠ 0) :
    IntervalIntegrable (fun t ↦ ‖curveCurvatureVector γ t‖ * ‖deriv γ t‖) volume 0 1 := by
  let T := fun t ↦ normalize (deriv γ t)
  have hc : ContinuousOn (fun t ↦ ‖deriv T t‖) J := by
    intro t ht
    have hd : ContDiffAt ℝ 1 (deriv γ) t := (hγ t ht).derivWithin (by decide)
    have hT : ContDiffAt ℝ 1 T t :=
      (((hd.norm ℝ (hv t ht)).inv (norm_ne_zero_iff.mpr (hv t ht))).smul hd)
    have hT' : ContDiffAt ℝ 0 (deriv T) t := hT.derivWithin (by decide)
    exact hT'.continuousAt.norm.continuousWithinAt
  exact (hc.congr (fun _ ht ↦ norm_curveCurvatureVector_mul_speed γ (hv _ ht))).intervalIntegrable_of_Icc
    zero_le_one

variable {M ι : Type*} [MeasurableSpace M] [Fintype ι]

private theorem integrable_on_spherical_pieces [CompleteSpace E]
    (slice : Measure M) (F : M → E) (c : ι → ℝ → M) (hc : ∀ i, Measurable (c i))
    (hArc : slice = Measure.sum fun i ↦ ((volume.restrict J°).withDensity
      (fun t ↦ ENNReal.ofReal ‖deriv (F ∘ c i) t‖)).map (c i))
    (f : M → ℝ) (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    (V : ι → ℝ → ℝ) (hV : ∀ i, ContinuousOn (V i) J)
    (hb : ∀ i t, t ∈ J° → f (c i t) * ‖deriv (F ∘ c i) t‖ ≤ V i t) :
    Integrable f slice := by
  classical
  borelize E
  rw [hArc]
  refine integrable_sum_measure ?_ (hasSum_fintype _).summable
  intro i
  have hm := (measurable_deriv (F ∘ c i)).norm
  rw [integrable_map_measure hf.aestronglyMeasurable (hc i).aemeasurable,
    integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
      (ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top))]
  simp only [comp_apply,ENNReal.toReal_ofReal (norm_nonneg _),smul_eq_mul]
  have hi : Integrable (V i) (volume.restrict J°) :=
    ((hV i).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  refine hi.mono' (hm.mul (hf.comp (hc i))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hf₀ _)),mul_comm]
  exact hb i t ht

variable [CompleteSpace E]

set_option maxHeartbeats 750000 in
/-- Compare two material integrals on a union of full periods. The selected
set may contain any number of periods, irrespective of ambient overlaps. -/
public theorem cone_integral_le_of_cyclic_traces
    {N : ι → ℕ} (μ : Measure M) (F : M → E)
    (c : (Σ b : ι, Fin (N b)) → ℝ → M) (hc : ∀ i, Measurable (c i))
    (hArc : μ = Measure.sum fun i ↦ ((volume.restrict J°).withDensity
      (fun t ↦ ENNReal.ofReal ‖deriv (F ∘ c i) t‖)).map (c i))
    (Γ : (Σ b : ι, Fin (N b)) → ℝ → E)
    (hΓ : ∀ i t, t ∈ J → ContDiffAt ℝ 2 (Γ i) t)
    (hv : ∀ i t, t ∈ J → deriv (Γ i) t ≠ 0) (x : E) (hx : ∀ i t, t ∈ J → Γ i t ≠ x)
    (hpos : ∀ b i j, finiteBoundaryAfter i j → Γ ⟨b,i⟩ 1 = Γ ⟨b,j⟩ 0)
    (hjoin : ∀ b i j, finiteBoundaryAfter i j →
      normalize (deriv (Γ ⟨b,i⟩) 1) = normalize (deriv (Γ ⟨b,j⟩) 0))
    (f κ : M → ℝ) (hf : Measurable f) (hf₀ : ∀ p, 0 ≤ f p) (hκ : Measurable κ)
    (hi : Integrable κ μ)
    (hfV : ∀ i t, t ∈ J° → f (c i t) * ‖deriv (F ∘ c i) t‖ ≤
      ‖deriv (fun u ↦ normalize (Γ i u - x)) t‖)
    (hVκ : ∀ i t, t ∈ J° → ‖curveCurvatureVector (Γ i) t‖ * ‖deriv (Γ i) t‖ ≤
      κ (c i t) * ‖deriv (F ∘ c i) t‖)
    {Z : Set M} (hZ : MeasurableSet Z)
    (hsel : ∀ b, (∀ j t, t ∈ J° → c ⟨b,j⟩ t ∈ Z) ∨ (∀ j t, t ∈ J° → c ⟨b,j⟩ t ∉ Z)) :
    IntegrableOn f Z μ ∧ (∫ p in Z, f p ∂μ) ≤ ∫ p in Z, κ p ∂μ := by
  classical
  let V i t := ‖deriv (fun u ↦ normalize (Γ i u - x)) t‖
  have hvC (i) : ContinuousOn (V i) J := continuousOn_curve_radial_speed (hΓ i) (hx i)
  have hif := integrable_on_spherical_pieces μ F c hc hArc f hf hf₀ V hvC hfV
  obtain ⟨hfI,hfE⟩ := integral_sum_open_phase_arclength μ F c hc hArc (Z.indicator f)
    (hf.indicator hZ) (hif.indicator hZ)
  obtain ⟨hκI,hκE⟩ := integral_sum_open_phase_arclength μ F c hc hArc (Z.indicator κ)
    (hκ.indicator hZ) (hi.indicator hZ)
  refine ⟨hif.integrableOn,?_⟩
  rw [← integral_indicator hZ,← integral_indicator hZ,hfE,hκE,Fintype.sum_sigma,Fintype.sum_sigma]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rcases hsel b with h | h
  · have hbound := spherical_length_le_cyclic_piecewise_curvatureVector
      (fun i ↦ Γ ⟨b,i⟩) (fun i ↦ hΓ ⟨b,i⟩) (fun i ↦ hv ⟨b,i⟩)
      (fun i ↦ hx ⟨b,i⟩) (hpos b) (hjoin b)
    refine le_trans ?_ (le_trans hbound ?_)
    · refine Finset.sum_le_sum fun j _ ↦ intervalIntegral.integral_mono_on_of_le_Ioo
        zero_le_one (hfI ⟨b,j⟩) ((hvC ⟨b,j⟩).intervalIntegrable_of_Icc zero_le_one) ?_
      intro t ht
      rw [indicator_of_mem (h j t ht)]
      exact hfV ⟨b,j⟩ t ht
    · refine Finset.sum_le_sum fun j _ ↦ intervalIntegral.integral_mono_on_of_le_Ioo
        zero_le_one (integrable_curve_curvature_speed (hΓ ⟨b,j⟩) (hv ⟨b,j⟩)) (hκI ⟨b,j⟩) ?_
      intro t ht
      rw [indicator_of_mem (h j t ht)]
      exact hVκ ⟨b,j⟩ t ht
  · refine Finset.sum_le_sum fun j _ ↦ intervalIntegral.integral_mono_on_of_le_Ioo
      zero_le_one (hfI ⟨b,j⟩) (hκI ⟨b,j⟩) ?_
    intro t ht
    simp only [indicator_of_notMem (h j t ht), le_refl]

end LeanGeometry.Ilmanen1995
