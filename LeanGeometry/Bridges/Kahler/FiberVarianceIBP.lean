module

public import LeanGeometry.Bridges.Kahler.FiberVarianceStokes
public import LeanGeometry.Geometry.Kahler.FiberVarianceOperator
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # Integration by parts for the weighted complex Laplacian

The smooth positive volume and the Kähler form are independent.
Integrating the divergence of a complex gradient multiplied by the
conjugate of a test yields the sesquilinear energy pairing.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA MeasureTheory
open scoped Manifold ContDiff ComplexConjugate

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

/-- The metric dual of the antiholomorphic differential transforms as
a smooth vector field. -/
theorem isSmoothChartField_barGradient (hw : IsPositiveForm w) (u : FunC) :
    IsSmoothChartField (hw.chartBarGradient u) where
  smooth e _ hz := hw.chartBarGradient_smooth u e hz
  change e q _ hz hx := hw.chartBarGradient_change u e q hz hx

variable [T2Space X]

/-- The weighted complex Laplacian takes smooth functions to smooth functions. -/
theorem smooth_fiberLaplacian (hw : IsPositiveForm w) (Ω : PositiveVolume n X) (u : FunC) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (hw.fiberLaplacian Ω u) :=
  (hw.smooth_fiberDivergence Ω (hw.isSmoothChartField_barGradient u)).neg

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

variable [CompactSpace X]

theorem memLp_fiberLaplacian (hw : IsPositiveForm w) (Ω : PositiveVolume n X) (u : FunC) :
    MemLp (hw.fiberLaplacian Ω u) 2 (hw.measureOfVolume Ω) := by
  let := hw.measureOfVolume_finite Ω
  exact (hw.smooth_fiberLaplacian Ω u).continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The image of the operator has mean zero. -/
theorem integral_fiberLaplacian (hw : IsPositiveForm w) (Ω : PositiveVolume n X) (u : FunC) :
    (∫ x, hw.fiberLaplacian Ω u x ∂(hw.measureOfVolume Ω)) = 0 := by
  change (∫ x, -fiberDivergenceOn Ω (hw.chartBarGradient u) x ∂(hw.measureOfVolume Ω)) = 0
  rw [integral_neg, hw.integral_fiberDivergence Ω (hw.isSmoothChartField_barGradient u), neg_zero]

/-- Integration by parts with an arbitrary complex test. -/
theorem integral_fiberLaplacian_mul (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    (t u : FunC) :
    (∫ x, conj (t x) * hw.fiberLaplacian Ω u x ∂(hw.measureOfVolume Ω)) =
    ∫ x, let e := achart V x
         star (barCoeffs (t ∘ e.val.symm) (e.val x)) ⬝ᵥ hw.chartBarGradient u e (e.val x)
      ∂(hw.measureOfVolume Ω) := by
  let := hw.measureOfVolume_finite Ω
  let Z (e : Chart n X) (y : V) := star (t (e.val.symm y)) • hw.chartBarGradient u e y
  have hZ : IsSmoothChartField Z := hw.isSmoothChartField_conj_barGradient t u
  have hD : Integrable (fiberDivergenceOn Ω Z) (hw.measureOfVolume Ω) :=
    (hw.smooth_fiberDivergence Ω hZ).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF : Integrable (fun x ↦ conj (t x) * hw.fiberLaplacian Ω u x) (hw.measureOfVolume Ω) :=
    ((Complex.continuous_conj.comp t.contMDiff.continuous).mul
      (hw.smooth_fiberLaplacian Ω u).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  refine Eq.trans (b := ∫ x, conj (t x) * hw.fiberLaplacian Ω u x + fiberDivergenceOn Ω Z x
    ∂(hw.measureOfVolume Ω)) ?_ (integral_congr_ae ?_)
  · rw [integral_add hF hD, hw.integral_fiberDivergence Ω hZ, add_zero]
  filter_upwards with x
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source V x
  have hz := e.val.map_source hx
  have h := fiberDivergence_conj_smul (Real.log ∘ Ω.density e)
    ((smooth_complex_in_chart t e hz).differentiableAt (by simp))
    ((hw.chartBarGradient_smooth u e hz).differentiableAt (by simp))
  change fiberDivergenceOn Ω Z x = _ at h
  rw [h, Function.comp_apply, e.val.left_inv hx, ← add_assoc]
  change conj (t x) * -fiberDivergenceOn Ω (hw.chartBarGradient u) x +
    conj (t x) * fiberDivergenceOn Ω (hw.chartBarGradient u) x + _ = _
  rw [mul_neg, neg_add_cancel, zero_add]

/-- The real part of the diagonal test is the nonnegative ∂̄ energy. -/
theorem integral_fiberLaplacian_self (hw : IsPositiveForm w) (Ω : PositiveVolume n X) (u : FunC) :
    (∫ x, conj (u x) * hw.fiberLaplacian Ω u x ∂(hw.measureOfVolume Ω)).re =
      ∫ x, hw.barEnergy u x ∂(hw.measureOfVolume Ω) := by
  let := hw.measureOfVolume_finite Ω
  have hF : Integrable (fun x ↦ conj (u x) * hw.fiberLaplacian Ω u x) (hw.measureOfVolume Ω) :=
    ((Complex.continuous_conj.comp u.contMDiff.continuous).mul
      (hw.smooth_fiberLaplacian Ω u).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hE : Integrable (hw.barEnergy u) (hw.measureOfVolume Ω) :=
    (hw.barEnergy_continuous u).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let Z (e : Chart n X) (y : V) := star (u (e.val.symm y)) • hw.chartBarGradient u e y
  have hZ : IsSmoothChartField Z := hw.isSmoothChartField_conj_barGradient u u
  have h := hw.integral_fiberDivergence_re Ω hZ
  change (∫ x, (fiberDivergenceOn Ω Z x).re ∂(hw.measureOfVolume Ω)) = 0 at h
  have he : (fun x ↦ (fiberDivergenceOn Ω Z x).re) =
      fun x ↦ hw.barEnergy u x - RCLike.re (conj (u x) * hw.fiberLaplacian Ω u x) := by
    funext x
    dsimp only [fiberDivergenceOn, Z]
    exact hw.fiberLaplacian_product Ω u x
  rw [he, integral_sub hE hF.re, integral_re hF] at h
  exact (sub_eq_zero.mp h).symm

end LeanGeometry.Kahler.IsPositiveForm
