import LeanGeometry.Bridges.Kahler.ShrinkerRegularSplitting
import LeanGeometry.Bridges.Kahler.ShrinkerRigidity
import LeanGeometry.Bridges.Kahler.ShrinkerSimplyConnected
import LeanGeometry.Bridges.Kahler.ConstantScalarFlow

import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.FinCases

open KAWA LeanGeometry.Kahler DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold

namespace SmoothEndpointsRegularClientLocal

-- Reuse the prior independent real-to-form adapter after recording the first opinion.
-- Source test/independent/XuZhangCompactness.lean, private forms_ext/ricci_pair/soliton.
namespace RealInput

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

end RealInput

universe u
local notation "V(" n ")" => (Fin n → ℂ)
local notation "M(" n ")" => 𝓘(ℂ, V(n))
local notation "J(" n ")" => realEuclideanModel n
local notation "R(" n ")" => EuclideanSpace ℝ (Fin (2 * n))

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold M(n) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

omit [ConnectedSpace X] in
private theorem ricci_at_center (hw : IsPositiveForm w) (x : X) (u : TangentSpace J(n) x) :
    ricciTensor (realMetricOfPositive w hw) x u u =
      hw.ricci.val (achart V(n) x) (chartAt V(n) x x)
        ![(euclideanModelEquiv n).symm u, Complex.I • (euclideanModelEquiv n).symm u] := by
  rw [← ricciFun_eq_ricciTensor_of_basis_identity _ _ (chartRiemannBasisIdentity_LeviCivita _ _),
    hw.ricciFun_eq_realMetricAt (realMetricOfPositive_inner w hw),
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, realMetricAt_apply]

omit [ConnectedSpace X] in
-- Use the pointwise transitive bridge to read the tensor in any chart.
private theorem ricci_in_coordinates (hw : IsPositiveForm w) (e : Chart n X)
    (z : V(n)) (hz : z ∈ e.val.target) (v : V(n)) :
    ∃ u : TangentSpace J(n) (e.val.symm z),
      hw.ricci.val e z ![v, Complex.I • v] =
        ricciTensor (realMetricOfPositive w hw) (e.val.symm z) u u := by
  let x := e.val.symm z
  let p := achart V(n) x
  let L := fderiv ℂ (p.val ∘ e.val.symm) z
  refine ⟨euclideanModelEquiv n (L v), ?_⟩
  erw [ricci_at_center hw x, ContinuousLinearEquiv.symm_apply_apply]
  have h := hw.ricci.property.2.2 e p z hz (mem_chart_source _ x) v (Complex.I • v)
  rw [map_smul] at h
  exact h

variable (hw : IsPositiveForm w) (hcomplete : IsCompleteMetric w) (ha : 0 < a)
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z)
    (heq : ∀ (x : X) (u v : TangentSpace J(n) x),
      ricciTensor (realMetricOfPositive w hw) x u v + hessFun (realMetricOfPositive w hw) f x u v =
        a * (realMetricOfPositive w hw).inner x u v)

include hcomplete ha hhol heq in
theorem global_product_real (hR : ∀ (x : X) (u : TangentSpace J(n) x),
    0 ≤ ricciTensor (realMetricOfPositive w hw) x u u) :
    ∃ k : ℕ, k ≤ n ∧ ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T3Space N)
      (_ : CompactSpace N) (_ : ConnectedSpace N) (_ : ChartedSpace V(n-k) N)
      (_ : IsManifold M(n-k) ω N) (b : ↥(closedForms (n-k) N))
      (F : C^∞⟮𝓘(ℝ, V(n-k)), N; ℝ⟯) (σ : Fin n ≃ Fin k ⊕ Fin (n-k))
      (φ : X ≃ₜ V(k) × N) (hb : IsKahlerRicciShrinker b F a),
      IsHolomorphicProduct w b σ φ ∧
      (∀ y, F y = f (φ.symm (0,y))) ∧
      (∀ x, f x = (a / 2) * ∑ i, ‖(φ x).1 i‖ ^ 2 + F (φ x).2) ∧
      ContMDiff M(n) (M(k).prod M(n-k)) ω φ ∧
      (∀ x, Function.Bijective (mfderiv M(n) (M(k).prod M(n-k)) φ x)) ∧
      (∀ (y : N) (v : TangentSpace J(n-k) y),
        0 ≤ ricciTensor (realMetricOfPositive b hb.positive) y v v) ∧
      (∀ (y : N) (u v : TangentSpace J(n-k) y),
        ricciTensor (realMetricOfPositive b hb.positive) y u v +
          hessFun (realMetricOfPositive b hb.positive) F y u v =
          a * (realMetricOfPositive b hb.positive).inner y u v) := by
  let hs : IsKahlerRicciShrinker w f a := RealInput.soliton hw hcomplete ha hhol heq
  obtain ⟨k,hk,N,t,h₃,hcomp,hconn,C,hm,b,F,σ,φ,hb,hpb,hr,hf⟩ :=
    hs.exists_product_via_regular_fibers (fun e z hz v ↦ by
      obtain ⟨u,hu⟩ := ricci_in_coordinates hw e z hz v
      exact hu.symm ▸ hR _ u)
  refine ⟨k,hk,N,t,h₃,hcomp,hconn,C,hm,b,F,σ,φ,hb,hpb,?_,hf,hpb.contMDiff,
    hpb.bijective_mfderiv hw,?_,hb.real_equation (realMetricOfPositive_inner b hb.positive)⟩
  · intro y
    simpa using (hf (φ.symm (0,y))).symm
  intro y v
  rw [← ricciFun_eq_ricciTensor_of_basis_identity _ _ (chartRiemannBasisIdentity_LeviCivita _ _),
    hb.positive.ricciFun_eq_realMetricAt (realMetricOfPositive_inner b hb.positive),
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, realMetricAt_apply]
  exact hr (achart V(n-k) y) _ ((chartAt V(n-k) y).map_source (mem_chart_source _ _)) _

include hcomplete ha hhol heq in
theorem compact_real (hR : ∀ (x : X) (u : TangentSpace J(n) x),
    0 ≤ ricciTensor (realMetricOfPositive w hw) x u u)
    (hp : ∃ p : X, ∀ u : TangentSpace J(n) p, u ≠ 0 →
      0 < ricciTensor (realMetricOfPositive w hw) p u u) : CompactSpace X := by
  let hs : IsKahlerRicciShrinker w f a := RealInput.soliton hw hcomplete ha hhol heq
  apply hs.compactSpace_via_regular_fibers
  · intro e z hz v
    obtain ⟨u,hu⟩ := ricci_in_coordinates hw e z hz v
    exact hu.symm ▸ hR _ u
  obtain ⟨p,hp⟩ := hp
  refine ⟨achart V(n) p,chartAt V(n) p p,
    (chartAt V(n) p).map_source (mem_chart_source _ _),fun v hv ↦ ?_⟩
  have hh := hp (euclideanModelEquiv n v) ((euclideanModelEquiv n).map_ne_zero_iff.mpr hv)
  erw [ricci_at_center hw p, ContinuousLinearEquiv.symm_apply_apply] at hh
  exact hh

include hcomplete ha hhol heq in
theorem rigid_real (hc : ∃ c : ℝ, ∀ x, metricScalarAt (realMetricOfPositive w hw) x = c) :
    ∃ k : ℕ, k ≤ n ∧ ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T3Space N)
      (_ : CompactSpace N) (_ : ConnectedSpace N) (_ : ChartedSpace V(n-k) N)
      (_ : IsManifold M(n-k) ω N) (b : ↥(closedForms (n-k) N))
      (F : C^∞⟮𝓘(ℝ, V(n-k)), N; ℝ⟯) (hb : IsKahlerRicciShrinker b F a)
      (σ : Fin n ≃ Fin k ⊕ Fin (n-k)) (φ : X ≃ₜ V(k) × N)
      (ψ : X ≃ₜ N × R(k)) (η : X ≃ₜ TrivialProductQuotient N k),
      IsHolomorphicProduct w b σ φ ∧
      (∀ (y : N) (u v : TangentSpace J(n-k) y),
        ricciTensor (realMetricOfPositive b hb.positive) y u v = a * (realMetricOfPositive b hb.positive).inner y u v) ∧
      (∀ z y y', f (φ.symm (z,y)) = f (φ.symm (z,y'))) ∧
      Finite (TrivialProductGroup N k) ∧
      (∀ γ : TrivialProductGroup N k, IsProductMetricIsometry b γ.val) ∧
      (∀ x, (ψ x).1 = (φ x).2) ∧ IsRealProduct w b ψ ∧
      (∀ x, η x = Quotient.mk'' (ψ x)) ∧ IsTrivialQuotientIsometry w b η ∧
      ∃ K : ℝ, (∀ y, F y = K) ∧ ∀ x, f x = (a / 2) * ‖(ψ x).2‖ ^ 2 + K := by
  let hs : IsKahlerRicciShrinker w f a := RealInput.soliton hw hcomplete ha hhol heq
  obtain ⟨c,hc⟩ := hc
  obtain ⟨k,hk,N,t,h₃,hcomp,hconn,C,hm,b,F,σ,φ,hb,hpb,_,he,hconst,hfin,hi,ψ,η,
    hψ,hη,hr,hq,hpot⟩ := hs.exists_rigid_product_with_potential hc
  exact ⟨k,hk,N,t,h₃,hcomp,hconn,C,hm,b,F,hb,σ,φ,ψ,η,hpb,he,hconst,hfin,hi,hψ,hr,hη,hq,hpot⟩

assert_no_sorry global_product_real
assert_no_sorry compact_real
assert_no_sorry rigid_real
#print axioms global_product_real
#print axioms compact_real
#print axioms rigid_real
end SmoothEndpointsRegularClientLocal

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_product_via_regular_fibers
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.compactSpace_via_regular_fibers
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_rigid_product_with_potential
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.simplyConnectedSpace
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_gradient_flow_of_constant_scalar
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.ricci_nonneg_of_constant_scalar_via_flow

#print axioms LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_product_via_regular_fibers
#print axioms LeanGeometry.Kahler.IsKahlerRicciShrinker.compactSpace_via_regular_fibers
#print axioms LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_rigid_product_with_potential
#print axioms LeanGeometry.Kahler.IsKahlerRicciShrinker.simplyConnectedSpace
#print axioms LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_gradient_flow_of_constant_scalar
#print axioms LeanGeometry.Kahler.IsKahlerRicciShrinker.ricci_nonneg_of_constant_scalar_via_flow
