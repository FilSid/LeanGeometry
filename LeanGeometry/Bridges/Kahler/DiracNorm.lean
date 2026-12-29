module

public import LeanGeometry.Geometry.Kahler.DiracPairing
public import LeanGeometry.Bridges.Kahler.WeightedCompact
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Weighted inner product of polyvectors on a compact Kähler manifold -/

public section
namespace LeanGeometry.Kahler.PolySection

open KAWA MeasureTheory
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {w : ↥(closedForms n X)} {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

theorem pair_integrable (u v : PolySection hw f) : Integrable (u.pair v) (hw.weightedVolume f) := by
  have := hw.weightedVolume_isFiniteMeasureOnCompacts f
  exact (u.pair_continuous v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem pair_integral_re (u : PolySection hw f) :
    (∫ x, (u.pair u x).re ∂hw.weightedVolume f) =
      (∫ x, u.pair u x ∂hw.weightedVolume f).re := integral_re (u.pair_integrable u)

/-- The integral of the pointwise Hermitian form is positive definite. -/
@[expose, instance_reducible] def weightedCore (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯) :
    InnerProductSpace.Core ℂ (PolySection hw f) where
  inner u v := ∫ x, u.pair v x ∂hw.weightedVolume f
  conj_inner_symm u v := by
    rw [← integral_conj]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ pair_conj u v x)
  re_inner_nonneg u := by
    change 0 ≤ (∫ x, u.pair u x ∂hw.weightedVolume f).re
    rw [← pair_integral_re u]
    exact integral_nonneg u.pair_nonneg
  add_left u v t := by
    simp only [pair_add_left]
    exact integral_add (u.pair_integrable t) (v.pair_integrable t)
  smul_left u v c := by
    simp only [pair_smul_left, integral_const_mul]
    rfl
  definite u h := by
    have := hw.weightedVolume_isOpenPosMeasure f
    have hzero : (∫ x, (u.pair u x).re ∂hw.weightedVolume f) = 0 := by
      rw [pair_integral_re u, h, Complex.zero_re]
    have he := (integral_eq_zero_iff_of_nonneg u.pair_nonneg (u.pair_integrable u).re).mp hzero
    exact u.eq_zero_of_pair (congrFun (Measure.eq_of_ae_eq he
      (Complex.continuous_re.comp (u.pair_continuous u)) continuous_const))

instance : NormedAddCommGroup (PolySection hw f) := (weightedCore hw f).toNormedAddCommGroup

instance : InnerProductSpace ℂ (PolySection hw f) :=
  letI := weightedCore hw f
  InnerProductSpace.ofCore _

theorem inner_eq_integral (u v : PolySection hw f) :
    ⟪u, v⟫_ℂ = ∫ x, u.pair v x ∂hw.weightedVolume f := rfl

theorem norm_sq_eq_integral (u : PolySection hw f) :
    ‖u‖ ^ 2 = ∫ x, (u.pair u x).re ∂hw.weightedVolume f := by
  rw [pair_integral_re u, ← inner_eq_integral]
  exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) u

end
end LeanGeometry.Kahler.PolySection
