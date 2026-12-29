module

public import LeanGeometry.Bridges.Kahler.ShrinkerRealVariation
public import LeanGeometry.Bridges.Kahler.ShrinkerRealGrowthIndex
public import DifferentialGeometry.Geometry.Operator.Hessian.Defs
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Connection.Hessian.Scalar
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sharp potential growth on minimizing geodesics

The directional soliton equation gives the exact index integrand of
the shifted potential. One constant works for every minimizing segment
starting at the chosen point and every time on the segment.
-/

public section
namespace LeanGeometry.Kahler

open Manifold Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Geodesic.Equation
open scoped ContDiff Manifold

private theorem quotient_bound_of_sqrt {a F t C : ℝ} (ha : 0 < a)
    (hF : 0 < F) (ht : 1 ≤ t) (hC : 0 ≤ C)
    (hr : |√(2 * F / a) - t| ≤ C) :
    |2 * F / (a * t) - t| ≤ C * (C + 2) := by
  let r := √(2 * F / a)
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hr' : 0 ≤ r := Real.sqrt_nonneg _
  have he : 2 * F / (a * t) - t = (r - t) * (r + t) / t := by
    rw [mul_comm (r - t), ← sq_sub_sq, show r ^ 2 = 2 * F / a from Real.sq_sqrt (by positivity)]
    field_simp
  have hu : r - t ≤ C := (abs_le.mp hr).2
  have hsum : r + t ≤ (C + 2) * t := by
    linarith only [hu, mul_le_mul_of_nonneg_left ht hC]
  rw [he, abs_div, abs_of_pos ht', abs_mul, abs_of_nonneg (add_nonneg hr' ht'.le),
    div_le_iff₀ ht', mul_assoc C]
  exact mul_le_mul hr hsum (add_nonneg hr' ht'.le) hC

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
/-- The normalized radius differs from arc length by a bounded amount.
Beyond unit distance, the squared radius divided by arc length satisfies
the same type of bound. Neither constant depends on the chosen segment. -/
theorem exists_growth_on_minimizing_geodesics (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {a b : ℝ} (ha : 0 < a) (hp : ∀ x, 0 < f x + b)
    (he : ∀ x (v : TangentSpace I x), ricciTensor g x v v + hessFun g f x v v =
      a * g.inner x v v)
    (hb : ∀ (γ : ℝ → M) (t : ℝ), MDifferentiableAt 𝓘(ℝ) I γ t →
      g.inner (γ t) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) = 1 →
      (deriv (f ∘ γ) t) ^ 2 ≤ 2 * a * (f (γ t) + b)) (p : M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (γ : ℝ → M) (L : ℝ), γ 0 = p → 0 ≤ L →
      ContMDiff 𝓘(ℝ) I ∞ γ → IsGeodesicOn g γ (Icc 0 L) →
      (∀ η : ℝ → M, ContMDiffOn 𝓘(ℝ) I 1 η (Icc 0 L) →
        η 0 = γ 0 → η L = γ L → Curve.arcLength g γ 0 L ≤ Curve.arcLength g η 0 L) →
      (∀ t ∈ Icc 0 L,
        g.inner (γ t) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) = 1) →
      (∀ t ∈ Icc 0 L, |√(2 * (f (γ t) + b) / a) - t| ≤ C) ∧
      ∀ t ∈ Icc 1 L, |2 * (f (γ t) + b) / (a * t) - t| ≤ C := by
  have hm : 0 ≤ (Module.finrank ℝ E - 1 : ℝ) := sub_nonneg.mpr (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E)))
  obtain ⟨C, hC, hbound⟩ := exists_sqrt_growth_of_index_integral ha hm
  let A := √(2 * (f p + b) / a) + C
  have hA : 0 < A := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hC
  refine ⟨A * (A + 2), by positivity, ?_⟩
  intro γ L hstart hL hγ hgeo hmin hunit
  have h : ContDiff ℝ ∞ (f ∘ γ) := contMDiff_iff_contDiff.mp (hf.comp hγ)
  have h' : ContDiff ℝ ∞ (deriv (f ∘ γ)) := (contDiff_infty_iff_deriv.mp h).2
  have hr : ∀ t ∈ Icc 0 L, |√(2 * (f (γ t) + b) / a) - t| ≤ A := by
    unfold A
    rw [← hstart]
    refine hbound (F := fun t ↦ f (γ t) + b) hL
      (fun t _ ↦ ((h.differentiable (by simp) t).hasDerivAt).add_const b)
      (fun t _ ↦ (h'.differentiable (by simp) t).hasDerivAt) (h'.continuous_deriv (by simp))
      (fun t _ ↦ hp (γ t)) (fun t ht ↦ hb γ t (hγ.mdifferentiable (by simp) t) (hunit t ht)) ?_
    intro hL' w hw h₀ h₁
    have hi := index_integral_nonneg_of_minimizing g hγ hL' hgeo hmin hunit w hw h₀ h₁
    refine hi.trans_eq (intervalIntegral.integral_congr ?_)
    rw [uIcc_of_le hL]
    intro t ht
    let v := mfderiv 𝓘(ℝ) I γ t (1 : ℝ)
    have hD : deriv (deriv (f ∘ γ)) t = hessFun g f (γ t) v v := by
      rw [hessFun_eq_abstract g hf]
      have hh := abstractHessian_apply_velocity_of_hasGeodesicEquationAt g (γ := γ) (t := t)
        (hf.contMDiffAt.of_le (by simp)) (hγ.contMDiffAt.of_le (by simp))
        (BoundarylessManifold.isInteriorPoint (I := I)) (hgeo t ht)
      rw [iteratedDeriv_succ, iteratedDeriv_one] at hh
      exact hh.symm
    have heq := he (γ t) v
    rw [show g.inner (γ t) v v = 1 from hunit t ht, mul_one] at heq
    dsimp only
    rw [hD, ← eq_sub_of_add_eq heq]
  refine ⟨fun t ht ↦ (hr t ht).trans ?_, fun t ht ↦ ?_⟩
  · exact le_mul_of_one_le_right hA.le (by linarith only [hA])
  · exact quotient_bound_of_sqrt ha (hp (γ t)) ht.1 hA.le
      (hr t ⟨zero_le_one.trans ht.1, ht.2⟩)

end LeanGeometry.Kahler
