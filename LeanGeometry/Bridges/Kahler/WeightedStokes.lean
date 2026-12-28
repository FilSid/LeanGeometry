module

public import LeanGeometry.Bridges.Kahler.GradientDivergence
public import LeanGeometry.Geometry.Kahler.ConeDrift
import LeanGeometry.Geometry.Kahler.ConeLocalEnergy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! # Weighted integration by parts for a Kähler metric

The regular-locus measure in Xu–Zhang §4 is exp(−f) times the Riemannian
volume of the given Kähler metric. Differentiating this factor supplies
the negative drift. No completeness or global energy bound is needed.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm
open KAWA Filter MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private noncomputable def weight (f : FunR) : FunR :=
  ⟨fun x ↦ Real.exp (-f x), Real.contDiff_exp.comp_contMDiff f.contMDiff.neg⟩

private theorem weight_deriv (hw : IsPositiveForm w) (f p : FunR) (x : X) :
    hw.gradientPair (weight f) p x = -(Real.exp (-f x) * hw.gradientPair f p x) := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hd := ((smooth_in_chart f e hz).differentiableAt (by simp)).hasFDerivAt.neg.exp
  change fderiv ℝ (fun y ↦ Real.exp ((-(f ∘ e.val.symm)) y)) (e.val x)
    (hw.chartGradient p e (e.val x)) = _
  rw [hd.fderiv, _root_.smul_apply, smul_eq_mul, _root_.neg_apply,
    Pi.neg_apply, Function.comp_apply, e.val.left_inv hx, mul_neg]
  rfl

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
variable [T2Space X] [SigmaCompactSpace X]

/-- The measure exp(−f) dvol of the same real metric, on the Borel sets. -/
@[expose] noncomputable def weightedVolume (hw : IsPositiveForm w) (f : FunR) :
    @Measure X (borel X) :=
  letI : MeasurableSpace X := borel X
  (riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw)).withDensity
    fun x ↦ ENNReal.ofReal (Real.exp (-f x))

/-- A nonempty open subset of the regular locus has positive weighted mass. -/
theorem weightedVolume_isOpenPosMeasure (hw : IsPositiveForm w) (f : FunR) :
    (hw.weightedVolume f).IsOpenPosMeasure := by
  let μ := riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw)
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
  have h : μ ≪ hw.weightedVolume f := by
    apply withDensity_absolutelyContinuous'
      f.contMDiff.continuous.neg.rexp.measurable.ennreal_ofReal.aemeasurable
    exact Eventually.of_forall fun _ ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  exact h.isOpenPosMeasure

/-- Smooth integration by parts with compact support on the regular locus. -/
theorem integral_driftLaplacian (hw : IsPositiveForm w) (f p t : FunR)
    (ht : HasCompactSupport t) :
    (∫ x, t x * hw.driftLaplacian f p x + hw.gradientPair t p x ∂(hw.weightedVolume f)) = 0 := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (-f x))) :=
    f.contMDiff.continuous.neg.rexp.measurable.ennreal_ofReal
  rw [weightedVolume, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have ht' : HasCompactSupport ((weight f * t : FunR) : X → ℝ) :=
    HasCompactSupport.mul_left (f := (weight f : X → ℝ)) ht
  refine Eq.trans (integral_congr_ae ?_) (hw.integral_scaledGradient_divergence (weight f * t) p ht')
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, hw.gradientPair_mul_left,
    hw.weight_deriv]
  simp only [driftLaplacian,
    show (weight f * t) x = Real.exp (-f x) * t x from rfl,
    show weight f x = Real.exp (-f x) from rfl]
  ring

end LeanGeometry.Kahler.IsPositiveForm
