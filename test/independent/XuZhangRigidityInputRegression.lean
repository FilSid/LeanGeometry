module

import LeanGeometry.Bridges.Kahler.ConstantScalarFlow
import LeanGeometry.Bridges.Kahler.ShrinkerRealScalar
import LeanGeometry.Bridges.Kahler.ShrinkerRealSoliton
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.FinCases

-- Reuse the compactness client’s real-input conversion for a separate regression.
namespace XuZhangCompactReview

open KAWA LeanGeometry.Kahler DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
  {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "T" => euclideanModelEquiv n
local notation "Ric" => DifferentialGeometry.Geometry.Curvature.ricciTensor

omit [IsManifold 𝓘(ℂ, V) ω X] in
private theorem forms_ext {α β : ↥(closedForms n X)}
    (h : ∀ (x : X) (u v : TangentSpace J x), realMetricAt α x u v = realMetricAt β x u v) :
    α = β := by
  apply closedForm_ext
  intro e z hz
  refine ContinuousAlternatingMap.ext fun t ↦ ?_
  have he : t = ![t 0, t 1] := by
    funext i
    fin_cases i <;> rfl
  let x := e.val.symm z
  let q := achart V x
  have hx : x ∈ q.val.source := mem_chart_source _ _
  let D := fderiv ℂ (q.val ∘ e.val.symm) z
  have hp := h x (T (D (t 0))) (T (-(Complex.I • D (t 1))))
  erw [realMetricAt_apply, realMetricAt_apply, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul,
    neg_neg] at hp
  rw [he, α.property.2.2 e q z hz hx, β.property.2.2 e q z hz hx]
  exact hp

variable [T3Space X]

private theorem ricci_pair (hw : IsPositiveForm w) (x : X) (u v : TangentSpace J x) :
    Ric (realMetricOfPositive w hw) x u v = realMetricAt hw.ricci x u v := by
  let g := realMetricOfPositive w hw
  rw [← ricciFun_eq_ricciTensor_of_basis_identity g x (chartRiemannBasisIdentity_LeviCivita g x),
    hw.ricciFun_eq_realMetricAt (realMetricOfPositive_inner w hw)]
  rfl

private theorem soliton (hw : IsPositiveForm w) (hc : IsCompleteMetric w) (ha : 0 < a)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z)
    (he : ∀ (x : X) (u v : TangentSpace J x),
      Ric (realMetricOfPositive w hw) x u v + hessFun (realMetricOfPositive w hw) f x u v =
        a * (realMetricOfPositive w hw).inner x u v) :
    IsKahlerRicciShrinker w f a := by
  refine ⟨hw, hc, ha, hh, forms_ext ?_⟩
  intro x u v
  have h := he x u v
  erw [ricci_pair, hw.hessFun_eq_realMetricAt f (realMetricOfPositive_inner w hw)
    (fun e z hz ↦ (hh e z hz).differentiableAt (by simp)), realMetricOfPositive_inner,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, realMetricAt_apply, realMetricAt_apply,
    realMetricAt_apply] at h
  rw [realMetricAt_apply, realMetricAt_apply]
  exact h

variable [PreconnectedSpace X]

theorem real_ricci_sign_via_flow (hw : IsPositiveForm w) (hc : IsCompleteMetric w) (ha : 0 < a)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z)
    (he : ∀ (x : X) (u v : TangentSpace J x),
      Ric (realMetricOfPositive w hw) x u v + hessFun (realMetricOfPositive w hw) f x u v =
        a * (realMetricOfPositive w hw).inner x u v)
    {R : ℝ} (hR : ∀ x, Curvature.metricScalarAt (realMetricOfPositive w hw) x = R) :
    ∀ x (u : TangentSpace J x), 0 ≤ Ric (realMetricOfPositive w hw) x u u := by
  have hs := soliton hw hc ha hh he
  have hc' (x : X) : hs.positive.scalar x = R / 2 := by
    have ht := hs.positive.metricScalarAt_eq_two_mul_scalar
      (realMetricOfPositive_inner w hw) x
    rw [hR] at ht
    exact (eq_div_iff_mul_eq two_ne_zero).mpr ((mul_comm _ _).trans ht.symm)
  intro x u
  rw [ricci_pair, realMetricAt_apply]
  exact hs.ricci_nonneg_of_constant_scalar_via_flow hc' (achart V x)
    ((chartAt V x).map_source (mem_chart_source _ _)) _

assert_no_sorry real_ricci_sign_via_flow
#print axioms real_ricci_sign_via_flow
end XuZhangCompactReview
