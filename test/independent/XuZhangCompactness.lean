module

import LeanGeometry.Bridges.Kahler.ShrinkerProjectionLimit
import LeanGeometry.Bridges.Kahler.ShrinkerRealSoliton
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.FinCases

/-! Independent review of Xu–Zhang Corollary 1.3 and the rescaled projection.

The compactness check starts with the real Hessian and Ricci tensor of the given Kähler metric.
The projection checks retain the proper potential and flow on the original manifold. -/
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

private theorem nonneg (hw : IsPositiveForm w)
    (hR : ∀ (x : X) (u : TangentSpace J x), 0 ≤ Ric (realMetricOfPositive w hw) x u u)
    (e : Chart n X) (z : V) (hz : z ∈ e.val.target) (v : V) :
    0 ≤ hw.ricci.val e z ![v, Complex.I • v] := by
  let x := e.val.symm z
  let q := achart V x
  have hx : x ∈ q.val.source := mem_chart_source _ _
  have h := hR x (T (fderiv ℂ (q.val ∘ e.val.symm) z v))
  erw [ricci_pair, realMetricAt_apply, ContinuousLinearEquiv.symm_apply_apply] at h
  rw [hw.ricci.property.2.2 e q z hz hx, map_smul]
  exact h

private theorem strict_point (hw : IsPositiveForm w)
    (hp : ∃ p : X, ∀ u : TangentSpace J p, u ≠ 0 →
      0 < Ric (realMetricOfPositive w hw) p u u) :
    ∃ (e : Chart n X) (z : V), z ∈ e.val.target ∧
      ∀ v : V, v ≠ 0 → 0 < hw.ricci.val e z ![v, Complex.I • v] := by
  obtain ⟨p, hp⟩ := hp
  refine ⟨achart V p, chartAt V p p, (chartAt V p).map_source (mem_chart_source V p), ?_⟩
  intro v hv
  have h := hp (T v) ((T).map_ne_zero_iff.mpr hv)
  erw [ricci_pair, realMetricAt_apply, ContinuousLinearEquiv.symm_apply_apply] at h
  exact h

variable [PreconnectedSpace X]
open Matrix MeasureTheory Filter Set
open scoped Topology ComplexOrder

/-- The point of strict positivity is chosen before the tangent vector. -/
theorem compact_real (hw : IsPositiveForm w) (hc : IsCompleteMetric w) (ha : 0 < a)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z)
    (he : ∀ (x : X) (u v : TangentSpace J x),
      Ric (realMetricOfPositive w hw) x u v + hessFun (realMetricOfPositive w hw) f x u v =
        a * (realMetricOfPositive w hw).inner x u v)
    (hR : ∀ (x : X) (u : TangentSpace J x), 0 ≤ Ric (realMetricOfPositive w hw) x u u)
    (hp : ∃ p : X, ∀ u : TangentSpace J p, u ≠ 0 →
      0 < Ric (realMetricOfPositive w hw) p u u) : CompactSpace X := by
  have hs := soliton hw hc ha hh he
  exact hs.compactSpace_of_ricci_pos (nonneg hw hR) (strict_point hw hp)

/-- Almost everywhere the rescaled metric tends to W times a W-self-adjoint projection
whose image lies in the Ricci kernel. -/
theorem projection (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (Φ : Flow ℝ X) (G : X → ℝ) (d : ℕ), d ≤ n ∧
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      IsProperMap G ∧ (∀ x, Tendsto (fun s ↦ Real.exp (-2 * a * s) * f (Φ s x)) atTop (𝓝 (G x))) ∧
      ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
        let z := (euclideanModelEquiv n).symm y
        let W := metricMatrix w e z
        ∃ P : Matrix (Fin n) (Fin n) ℂ, P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
          Tendsto (rescaledMetricMatrix w Φ a e z) atTop (𝓝 (W * P)) ∧
          (W * P).IsHermitian ∧
          ∀ v : V, metricMatrix hs.positive.ricci e z *ᵥ (P *ᵥ v) = 0 := by
  obtain ⟨b, Φ, G, d, hd, hγ, hr, hproper, hl, hp⟩ := hs.exists_ae_projection hR
  refine ⟨Φ, G, d, hd, hγ, hproper, ?_, ?_⟩
  · intro x
    have hh := (hl.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x)
    have h₀ : Tendsto (fun t : ℝ ↦ Real.exp (-2 * a * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (mul_neg_of_neg_of_pos (neg_lt_zero.mpr zero_lt_two) hs.scale_pos))
    have h := hh.sub (h₀.mul_const b)
    simp only [zero_mul, sub_zero, mul_add, add_sub_cancel_right] at h
    exact h
  intro e
  filter_upwards [hp e, ae_restrict_mem (potentialDomain e ⊤).isOpen.measurableSet] with y hy hyD
  let z := (euclideanModelEquiv n).symm y
  have hz : z ∈ e.val.target := hyD.1
  let W := metricMatrix w e z
  let A := limUnder atTop (rescaledMetricMatrix w Φ a e z)
  let P := W⁻¹ * A
  have hP : P ^ 2 = P := hy.1
  have hW : W * P = A :=
    W.mul_nonsing_inv_cancel_left _ (isUnit_iff_ne_zero.mpr (hs.positive.posDef e hz).det_pos.ne')
  have hm := hs.antitone_rescaled_pullbackPairing hR Φ hγ hr e hz
  have ht := tendsto_rescaledMetricMatrix w Φ a e hz
    (fun v ↦ ⟨(hm v).1, fun t ↦ ((hm v).2 t).1⟩)
  refine ⟨P, hP, hy.2, ?_, ?_, ?_⟩
  · rw [hW]
    exact ht.1
  · rw [hW]
    exact ht.2.1.isHermitian
  intro v
  apply hs.ricci_mulVec_eq_zero_of_limit_eq hR Φ hγ hr e hz
  have he : A * P = A := by rw [← hW, Matrix.mul_assoc, ← sq, hP]
  rw [mulVec_mulVec, mulVec_mulVec, he, hW]

/-- The same smooth primitive supplies the projected gradient in every chart. -/
theorem smooth_projection (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (b : ℝ) (Φ : Flow ℝ X) (G p : C^∞⟮𝓘(ℝ, V), X; ℝ⟯) (d : ℕ), d ≤ n ∧
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      IsProperMap G ∧ (∀ x, p x = G x / a) ∧
      TendstoLocallyUniformly (fun t x ↦ Real.exp (-2 * a * t) * (f (Φ t x) + b)) G atTop ∧
      (∀ x, 0 ≤ G x) ∧ (∀ t x, G (Φ t x) = Real.exp (2 * a * t) * G x) ∧
      (∀ x, hs.positive.gradientSq G x = 2 * a * G x) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target →
        let W := metricMatrix w e z
        ∃ P : Matrix (Fin n) (Fin n) ℂ, P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
          W * P = metricMatrix (ddC n X p) e z ∧ (W * P).IsHermitian ∧
          hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z := by
  obtain ⟨b, Φ, G, p, d, hd, hγ, hp, hproper, hl, hn, hscale, henergy, hproject⟩ :=
    hs.exists_smooth_projection hR
  refine ⟨b, Φ, G, p, d, hd, hγ, hproper, hp, hl, hn, hscale, henergy, ?_⟩
  intro e z hz W
  let A := metricMatrix (ddC n X p) e z
  have hW : W * (W⁻¹ * A) = A :=
    W.mul_nonsing_inv_cancel_left _ (isUnit_iff_ne_zero.mpr (hs.positive.posDef e hz).det_pos.ne')
  obtain ⟨h₁, h₂, h₃⟩ := hproject e z hz
  exact ⟨W⁻¹ * A, h₁, h₂, hW, hW.symm ▸ metricMatrix_isHermitian (ddC n X p) e hz, h₃⟩

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.compactSpace_of_ricci_pos
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_ae_projection
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_smooth_projection

assert_no_sorry compact_real
assert_no_sorry projection
assert_no_sorry smooth_projection

#print axioms LeanGeometry.Kahler.IsKahlerRicciShrinker.compactSpace_of_ricci_pos
#print axioms LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_ae_projection
#print axioms LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_smooth_projection
#print axioms compact_real
#print axioms projection
#print axioms smooth_projection

end XuZhangCompactReview
