module

public import LeanGeometry.Bridges.Kahler.RotatedGradientPairing
public import LeanGeometry.Geometry.Kahler.RicciShrinker
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # Distance preservation for the rotated gradient flow

The complex derivative of a holomorphic map determines its real tangent map
in the Euclidean model. Preservation of the Kähler form therefore gives
preservation of real inner products. Apply the length comparison to the
time maps in both directions to obtain equality of Riemannian distances.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Bundle Manifold Set MeasureTheory
open scoped ContDiff Manifold ENNReal

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "I" => 𝓘(ℂ, V)
local notation "J" => realEuclideanModel n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private theorem real_mfderiv_in_charts {P : X → X}
    (hd : ContMDiff J J ∞ P) (hh : ContMDiff I I ω P) (x : X) (u : E) :
    S (mfderiv J J P x u) =
      fderiv ℂ (chartAt V (P x) ∘ P ∘ (chartAt V x).symm) (chartAt V x x) (S u) := by
  have hx := mem_chart_source V x
  have hq : P ((chartAt V x).symm (chartAt V x x)) ∈ (chartAt V (P x)).source := by
    rw [(chartAt V x).left_inv hx]
    exact mem_chart_source _ _
  have hD : DifferentiableAt ℂ (chartAt V (P x) ∘ P ∘ (chartAt V x).symm) (chartAt V x x) :=
    (contDiffAt_comp_charts hh (achart V x) (achart V (P x))
      ((chartAt V x).map_source hx) hq).differentiableAt (by simp)
  rw [(hd.mdifferentiable (by simp) x).mfderiv_abuse, ModelWithCorners.range_eq_univ,
    fderivWithin_univ]
  change S (fderiv ℝ (euclideanModelEquiv n ∘
    ((chartAt V (P x) ∘ P ∘ (chartAt V x).symm) ∘ S))
    (euclideanModelEquiv n (chartAt V x x)) u) = _
  rw [ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
    hD.fderiv_restrictScalars ℝ]
  rfl

/-- A holomorphic map preserving the chart pairings of a Kähler form
preserves the associated real metric on tangent vectors. -/
theorem realMetricAt_mfderiv_of_pullbackPairing {P : X → X}
    (hd : ContMDiff J J ∞ P) (hh : ContMDiff I I ω P)
    (hp : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ u v : V,
      pullbackPairing w P e z u v = w.val e z ![u,v])
    (x : X) (u v : TangentSpace J x) :
    realMetricAt w (P x) (mfderiv J J P x u) (mfderiv J J P x v) = realMetricAt w x u v := by
  let e := achart V x
  let q := achart V (P x)
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hq : P (e.val.symm (e.val x)) ∈ q.val.source := by
    rw [e.val.left_inv hx]
    exact mem_chart_source _ _
  have hF := (contDiffAt_comp_charts hh e q hz hq).differentiableAt (by simp)
  have h := hp e _ hz (S u) (Complex.I • S v)
  rw [pullbackPairing_apply w hh.continuous e q hz hq hF] at h
  simp only [Function.comp_apply, e.val.left_inv hx, map_smul] at h
  rw [realMetricAt_apply, realMetricAt_apply, real_mfderiv_in_charts hd hh x u,
    real_mfderiv_in_charts hd hh x v]
  exact h

variable [T3Space X]

/-- The extended metric obtained by taking lengths for the real metric
of the positive form, with the original topology on the manifold. -/
@[expose, instance_reducible] noncomputable def IsPositiveForm.toEMetricSpace (hw : IsPositiveForm w) :
    EMetricSpace X :=
  let g := realMetricOfPositive w hw
  letI : RiemannianBundle (TangentSpace J : X → Type _) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace J : X → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  EMetricSpace.ofRiemannianMetric J X

/-- The induced distance agrees with the distance in any realization
of the real metric used in the completeness hypothesis. -/
theorem IsPositiveForm.toEMetricSpace_eq (hw : IsPositiveForm w)
    (g : ContMDiffRiemannianMetric J ∞ E (TangentSpace J : X → Type _))
    (hg : g.inner = realMetricAt w) :
    letI : RiemannianBundle (TangentSpace J : X → Type _) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (TangentSpace J : X → Type _) :=
      ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
    hw.toEMetricSpace = EMetricSpace.ofRiemannianMetric J X := by
  have he : g = realMetricOfPositive w hw := by
    have hi := hg.trans (realMetricOfPositive_inner w hw).symm
    cases g
    cases h : realMetricOfPositive w hw
    rw [h] at hi
    cases hi
    rfl
  subst g
  rfl

/-- The extended metric of a complete positive form is complete. -/
theorem IsPositiveForm.completeSpace (hw : IsPositiveForm w) (hc : IsCompleteMetric w) :
    letI := hw.toEMetricSpace
    CompleteSpace X := by
  obtain ⟨g,hg,hc⟩ := hc
  rw [hw.toEMetricSpace_eq g hg]
  exact hc

/-- A holomorphic flow of the rotated gradient acts by isometries of the
Riemannian distance for any realization of the given real metric. -/
theorem IsPositiveForm.isometry_rotated_gradient_flow (hw : IsPositiveForm w)
    (g : ContMDiffRiemannianMetric J ∞ E (TangentSpace J : X → Type _))
    (hg : g.inner = realMetricAt w) (f : FunR) (Φ : Flow ℝ X)
    (hγ : ∀ x, hw.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hsm : ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ))
    (hh : ∀ t, ContMDiff I I ω (Φ t)) (t : ℝ) :
    letI : RiemannianBundle (TangentSpace J : X → Type _) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (TangentSpace J : X → Type _) :=
      ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
    letI : EMetricSpace X := EMetricSpace.ofRiemannianMetric J X
    Isometry (Φ t) := by
  let : RiemannianBundle (TangentSpace J : X → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace J : X → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace X := EMetricSpace.ofRiemannianMetric J X
  have hd (s : ℝ) : ContMDiff J J ∞ (Φ s) := hsm.comp (contMDiff_const.prodMk contMDiff_id)
  have hi (s : ℝ) (x : X) (u v : TangentSpace J x) :
      g.inner (Φ s x) (mfderiv J J (Φ s) x u) (mfderiv J J (Φ s) x v) = g.inner x u v := by
    rw [hg]
    exact realMetricAt_mfderiv_of_pullbackPairing (hd s) (hh s) (fun e _ hz u v ↦
      hw.pullbackPairing_eq_of_rotated_gradient_flow f Φ hγ hsm hh e hz u v s) x u v
  have hle (s : ℝ) (x y : X) : edist (Φ s x) (Φ s y) ≤ edist x y := by
    by_contra! h
    change riemannianEDist J x y < riemannianEDist J (Φ s x) (Φ s y) at h
    obtain ⟨γ,h₀,h₁,hc,hlen,_,_⟩ := exists_lt_locally_constant_of_riemannianEDist_lt h zero_lt_one
    have hcomp : ContMDiff 𝓘(ℝ) J 1 (Φ s ∘ γ) := ((hd s).of_le (by simp)).comp hc
    refine not_lt_of_ge (riemannianEDist_le_pathELength hcomp.contMDiffOn
      (congrArg (Φ s) h₀) (congrArg (Φ s) h₁) zero_le_one) (lt_of_eq_of_lt ?_ hlen)
    rw [pathELength_eq_lintegral_mfderiv_Icc, pathELength_eq_lintegral_mfderiv_Icc]
    apply lintegral_congr
    intro r
    rw [mfderiv_comp_apply r ((hd s).mdifferentiable (by simp) _) (hc.mdifferentiable one_ne_zero _),
      ← ofReal_norm, ← ofReal_norm, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    exact congrArg (fun b : ℝ ↦ ENNReal.ofReal (√b)) (hi s _ _ _)
  intro x y
  refine le_antisymm (hle t x y) ?_
  simpa only [← Φ.map_add, neg_add_cancel, Φ.map_zero_apply] using hle (-t) (Φ t x) (Φ t y)

end LeanGeometry.Kahler
