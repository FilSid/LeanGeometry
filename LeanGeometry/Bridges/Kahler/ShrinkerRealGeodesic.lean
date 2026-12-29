module

public import LeanGeometry.Bridges.Kahler.ShrinkerRealVariation
public import DifferentialGeometry.Geometry.Operator.Hessian.Defs
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Connection.Hessian.Scalar
import LeanGeometry.Geometry.Kahler.ShrinkerRealIndex
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Quadratic growth along minimizing geodesics

We use the real soliton equation solely in the direction of the
geodesic. The estimate holds for an arbitrary Riemannian manifold
provided the stated relations hold along the chosen segment.
-/

public section
namespace LeanGeometry.Kahler

open Bundle Manifold Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Geodesic.Equation
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {γ : ℝ → M} {L : ℝ}

private theorem deriv_deriv_eq_hessFun (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {t : ℝ} (hg : HasGeodesicEquationAt g γ t) :
    deriv (deriv (f ∘ γ)) t =
      hessFun g f (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) := by
  rw [hessFun_eq_abstract g hf]
  have h := abstractHessian_apply_velocity_of_hasGeodesicEquationAt g (γ := γ) (t := t)
    (hf.contMDiffAt.of_le (by simp)) (hγ.contMDiffAt.of_le (by simp))
    (BoundarylessManifold.isInteriorPoint (I := I)) hg
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h
  exact h.symm

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
/-- Length bound on a minimizing unit-speed geodesic carrying a potential
with the soliton equation and the Hamilton bound along its velocity. -/
theorem sq_length_le_of_minimizing_geodesic [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hL : 0 < L)
    (hgeo : IsGeodesicOn g γ (Icc 0 L))
    (hmin : ∀ η : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc 0 L) →
      η 0 = γ 0 → η L = γ L → Curve.arcLength g γ 0 L ≤ Curve.arcLength g η 0 L)
    (hunit : ∀ t ∈ Icc 0 L,
      g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = 1)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a b A : ℝ} (ha : 0 < a)
    (hp : ∀ t ∈ Icc 0 L, 0 < f (γ t) + b)
    (hb : ∀ t ∈ Icc 0 L, (deriv (f ∘ γ) t) ^ 2 ≤ 2 * a * (f (γ t) + b))
    (he : ∀ t ∈ Icc 0 L, let v := mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)
      ricciTensor g (γ t) v v + hessFun g f (γ t) v v = a)
    (h₀ : f (γ 0) + b ≤ A) (h₁ : f (γ L) + b ≤ A) :
    a * L ^ 2 ≤ 2430 * ((Module.finrank ℝ E - 1 : ℝ) + 4 * A) := by
  have hm : 0 ≤ (Module.finrank ℝ E - 1 : ℝ) := sub_nonneg.mpr (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E)))
  have h : ContDiff ℝ ∞ (f ∘ γ) := contMDiff_iff_contDiff.mp (hf.comp hγ)
  have h' : ContDiff ℝ ∞ (deriv (f ∘ γ)) := (contDiff_infty_iff_deriv.mp h).2
  refine sq_length_le_of_index_integral (F := fun t ↦ f (γ t) + b) hL ha hm
    (fun t _ ↦ ((h.differentiable (by simp) t).hasDerivAt).add_const b)
    (fun t _ ↦ (h'.differentiable (by simp) t).hasDerivAt) hp hb h₀ h₁ ?_ ?_
  · have h'' : Continuous (deriv (deriv (f ∘ γ))) := h'.continuous_deriv (by simp)
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    apply Continuous.continuousOn
    fun_prop
  let w := fun t : ℝ ↦ t * (L - t)
  have hw (t : ℝ) : deriv w t = L - 2 * t := by
    have hw' := (hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub L)
    exact hw'.deriv.trans (by ring)
  have hi := index_integral_nonneg_of_minimizing g hγ hL hgeo hmin hunit w
    (contDiff_id.mul (contDiff_const.sub contDiff_id)) (by simp [w]) (by simp [w])
  refine hi.trans_eq (intervalIntegral.integral_congr ?_)
  rw [uIcc_of_le hL.le]
  intro t ht
  dsimp only
  rw [hw, deriv_deriv_eq_hessFun g hf hγ (hgeo t ht), ← eq_sub_of_add_eq (he t ht)]

end LeanGeometry.Kahler
