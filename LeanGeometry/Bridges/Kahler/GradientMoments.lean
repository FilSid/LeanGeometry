module

public import LeanGeometry.Bridges.Kahler.WeightedStokes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Finite gradient moments on the regular locus

The moment hypothesis in Xu–Zhang Definition 2.7 is unchanged by
normalizing the top wedge by the dimension factorial. Moments zero
and two give finite weighted volume and finite Dirichlet energy on
the same regular metric.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- All nonnegative real moments of the gradient norm against the
exponentially weighted Kähler volume, normalized by the dimension factorial. -/
@[expose] def HasFiniteGradientMoments (hw : IsPositiveForm w) (f : FunR) : Prop :=
  let μ := riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw)
  ∀ q : ℝ, 0 ≤ q →
    (∫⁻ x, ENNReal.ofReal ((Real.sqrt (hw.gradientSq f x)) ^ q) *
      ENNReal.ofReal (Real.exp (-f x)) ∂μ) < ⊤

/-- The raw top wedge and the normalized volume give the same finiteness condition. -/
theorem hasFiniteGradientMoments_iff_factorial_smul (hw : IsPositiveForm w) (f : FunR) :
    hw.HasFiniteGradientMoments f ↔
      let μ := riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw)
      ∀ q : ℝ, 0 ≤ q →
        (∫⁻ x, ENNReal.ofReal ((Real.sqrt (hw.gradientSq f x)) ^ q) *
          ENNReal.ofReal (Real.exp (-f x)) ∂((n.factorial : ℝ≥0∞) • μ)) < ⊤ := by
  unfold HasFiniteGradientMoments
  refine forall_congr' fun q ↦ forall_congr' fun _ ↦ ?_
  rw [lintegral_smul_measure, smul_eq_mul]
  have h : 1 ≤ (n.factorial : ℝ≥0∞) := by exact_mod_cast n.factorial_pos
  exact ⟨fun ht ↦ ENNReal.mul_lt_top (by simp) ht, fun ht ↦
    lt_of_le_of_lt (le_mul_of_one_le_left bot_le h) ht⟩

/-- The moment integrals are equivalent to ordinary integrability for
the weighted measure used in integration by parts. -/
theorem hasFiniteGradientMoments_iff_integrable (hw : IsPositiveForm w) (f : FunR) :
    hw.HasFiniteGradientMoments f ↔
      ∀ q : ℝ, 0 ≤ q →
        Integrable (fun x ↦ (Real.sqrt (hw.gradientSq f x)) ^ q) (hw.weightedVolume f) := by
  unfold HasFiniteGradientMoments
  refine forall_congr' fun q ↦ forall_congr' fun hq ↦ ?_
  have hq' : Continuous (fun x ↦ (Real.sqrt (hw.gradientSq f x)) ^ q) :=
    (hw.gradientSq_continuous f).sqrt.rpow_const fun _ ↦ Or.inr hq
  have hd : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (-f x))) :=
    f.contMDiff.continuous.neg.rexp.measurable.ennreal_ofReal
  rw [Integrable, and_iff_right hq'.aestronglyMeasurable,
    hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (Real.sqrt_nonneg _) _), weightedVolume,
    lintegral_withDensity_eq_lintegral_mul _ hd hq'.measurable.ennreal_ofReal]
  simp only [Pi.mul_apply, mul_comm]

/-- Only moments zero and two are required for the weighted energy argument. -/
theorem weightedVolume_of_finiteGradientMoments (hw : IsPositiveForm w) (f : FunR)
    (hm : hw.HasFiniteGradientMoments f) :
    IsFiniteMeasure (hw.weightedVolume f) ∧ Integrable (hw.gradientSq f) (hw.weightedVolume f) := by
  have hi := (hw.hasFiniteGradientMoments_iff_integrable f).mp hm
  constructor
  · apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp
    simpa only [Real.rpow_zero] using hi 0 le_rfl
  · simpa only [Real.rpow_two, Real.sq_sqrt (hw.gradientSq_nonneg f _)] using hi 2 zero_le_two

end LeanGeometry.Kahler.IsPositiveForm
