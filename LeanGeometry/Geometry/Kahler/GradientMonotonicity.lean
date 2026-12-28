module

public import LeanGeometry.Geometry.Kahler.Hamilton
import LeanGeometry.Geometry.Kahler.GradientVariation
import LeanGeometry.Geometry.Kahler.LocalGradientTransport
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local monotonicity of the rescaled metric and potential

Xu–Zhang §3. A single Hamilton normalization works across the manifold.
The local curve and its complex linearized equation are solved jointly,
so the variation estimates hold on one interval for every complex line.
This is a local ODE statement and requires no preexisting flow.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Matrix Set
open scoped Manifold ContDiff ComplexOrder MatrixOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

/-- Nonnegative Ricci curvature implies nonnegative complex scalar
curvature, including in complex dimension zero. -/
theorem IsPositiveForm.scalar_nonneg_of_ricci_nonneg (hw : IsPositiveForm w)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v, 0 ≤ hw.ricci.val e z ![v, I • v])
    (x : X) : 0 ≤ hw.scalar x := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hH := metricMatrix_isHermitian hw.ricci e hz
  have hB : (metricMatrix hw.ricci e (e.val x)).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_
    have h := hR e _ hz v
    rw [metricMatrix_eval _ e hz, mulVec_smul, dotProduct_smul, smul_eq_mul, I_mul_im] at h
    exact Complex.nonneg_iff.mpr ⟨(mul_nonneg_iff_of_pos_left zero_lt_two).mp h,
      (Complex.conj_eq_iff_im.mp (star_hermitian_pairing hH v v)).symm⟩
  obtain ⟨R, hR', hr⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.mp
    (hw.posDef e hz).inv.isStrictlyPositive
  have h := (hR'.posSemidef_star_left_conjugate_iff.mpr hB).trace_nonneg
  rw [trace_mul_cycle (star R), ← hr] at h
  exact (Complex.nonneg_iff.mp h).1

private theorem weighted_estimate {a ε : ℝ} {F R : ℝ → ℝ}
    (hF : ∀ t ∈ Ioo (-ε) ε, 0 ≤ F t)
    (hR : ∀ t ∈ Ioo (-ε) ε, 0 ≤ R t)
    (hd : ∀ t ∈ Ioo (-ε) ε, HasDerivAt F (2 * (a * F t - R t)) t) :
    let H := fun t ↦ Real.exp (-2 * a * t) * F t
    AntitoneOn H (Ioo (-ε) ε) ∧ ∀ t ∈ Ioo (-ε) ε,
      0 ≤ H t ∧ HasDerivAt H (-2 * Real.exp (-2 * a * t) * R t) t := by
  intro H
  have hh (t) (ht : t ∈ Ioo (-ε) ε) :
      HasDerivAt H (-2 * Real.exp (-2 * a * t) * R t) t := by
    convert ((hasDerivAt_id' t).const_mul (-2 * a)).exp.mul (hd t ht) using 1
    ring
  refine ⟨?_, fun t ht ↦ ⟨mul_nonneg (Real.exp_pos _).le (hF t ht), hh t ht⟩⟩
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo _ _)
    (fun t ht ↦ (hh t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hh t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.exp_pos _).le)
      (hR t (interior_subset ht)))

namespace IsKahlerRicciShrinker

variable [T3Space X] {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

private theorem potential_deriv (hs : IsKahlerRicciShrinker w f a)
    {b : ℝ} (hb : ∀ x, 2 * a * (f x + b) = hs.positive.gradientSq f x + 2 * hs.positive.scalar x)
    (e : Chart n X) (γ : ℝ → V) {t : ℝ} (ht : γ t ∈ e.val.target)
    (hγ : HasDerivAt γ (hs.positive.chartGradient f e (γ t)) t) :
    HasDerivAt (fun s ↦ f (e.val.symm (γ s)) + b)
      (2 * (a * (f (e.val.symm (γ t)) + b) - hs.positive.scalar (e.val.symm (γ t)))) t := by
  have hd := ((smooth_in_chart f e ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hγ
  rw [← hs.positive.chartGradient_pairing f e ht, ← hs.positive.gradientSq_apply f e ht] at hd
  have h (x : X) : 2 * (a * (f x + b) - hs.positive.scalar x) =
      hs.positive.gradientSq f x := by
    linarith only [hb x]
  rw [h]
  exact hd.add_const b

private theorem metric_deriv (hs : IsKahlerRicciShrinker w f a)
    (e : Chart n X) (γ : ℝ → V) (T : ℝ → V →L[ℂ] V) {t : ℝ} (ht : γ t ∈ e.val.target)
    (hγ : HasDerivAt γ (hs.positive.chartGradient f e (γ t)) t)
    (hT : ∀ v, HasDerivAt (fun s ↦ T s v)
      (fderiv ℝ (hs.positive.chartGradient f e) (γ t) (T t v)) t) (v : V) :
    HasDerivAt (fun s ↦ w.val e (γ s) ![T s v, I • T s v])
      (2 * (a * w.val e (γ t) ![T t v, I • T t v] -
        hs.positive.ricci.val e (γ t) ![T t v, I • T t v])) t := by
  have he : hs.positive.ricci.val e (γ t) ![T t v, I • T t v] +
      (ddC n X f).val e (γ t) ![T t v, I • T t v] = a * w.val e (γ t) ![T t v, I • T t v] :=
    congrArg (fun c : ↥(closedForms n X) ↦ c.val e (γ t) ![T t v, I • T t v]) hs.equation
  rw [← he, add_sub_cancel_left]
  simpa only [map_smul] using hs.positive.hasDerivAt_pairing f e γ
    (fun s ↦ T s v) (fun s ↦ T s (I • v)) ht hγ (hT v) (hT (I • v))

/-- One additive shift normalizes the potential on every chart. Through
each point a common solution of the gradient and variational equations
makes both rescaled quantities nonnegative and nonincreasing. The exact
derivatives detect the scalar curvature and the Ricci form respectively. -/
theorem exists_local_monotonicity [PreconnectedSpace X] (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, I • v]) :
    ∃ b : ℝ,
      (∀ x, 2 * a * (f x + b) = hs.positive.gradientSq f x + 2 * hs.positive.scalar x) ∧
      (∀ x, 0 ≤ f x + b) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target →
      ∃ ε : ℝ, 0 < ε ∧ ∃ (γ : ℝ → V) (T : ℝ → V →L[ℂ] V),
        γ 0 = z ∧ T 0 = ContinuousLinearMap.id ℂ V ∧
        (∀ t ∈ Ioo (-ε) ε, γ t ∈ e.val.target ∧
          HasDerivAt γ (hs.positive.chartGradient f e (γ t)) t ∧
          ∀ v, HasDerivAt (fun s ↦ T s v)
            (fderiv ℝ (hs.positive.chartGradient f e) (γ t) (T t v)) t) ∧
        let F := fun t ↦ Real.exp (-2 * a * t) * (f (e.val.symm (γ t)) + b)
        let G := fun v t ↦ Real.exp (-2 * a * t) * w.val e (γ t) ![T t v, I • T t v]
        (AntitoneOn F (Ioo (-ε) ε) ∧ ∀ t ∈ Ioo (-ε) ε, 0 ≤ F t ∧
          HasDerivAt F (-2 * Real.exp (-2 * a * t) * hs.positive.scalar (e.val.symm (γ t))) t) ∧
        ∀ v, AntitoneOn (G v) (Ioo (-ε) ε) ∧ ∀ t ∈ Ioo (-ε) ε, 0 ≤ G v t ∧
          HasDerivAt (G v) (-2 * Real.exp (-2 * a * t) *
            hs.positive.ricci.val e (γ t) ![T t v, I • T t v]) t := by
  obtain ⟨C, hC⟩ := hs.positive.hamilton_identity hs.equation hs.holomorphic
  have ha : 0 < 2 * a := mul_pos zero_lt_two hs.scale_pos
  let b := C / (2 * a)
  have hb (x) : 2 * a * (f x + b) = hs.positive.gradientSq f x + 2 * hs.positive.scalar x := by
    rw [mul_add, show b = C / (2 * a) from rfl, mul_div_cancel₀ _ ha.ne']
    linarith only [hC x]
  have hS := hs.positive.scalar_nonneg_of_ricci_nonneg hR
  have hn (x) : 0 ≤ f x + b := by
    rw [← mul_nonneg_iff_of_pos_left ha, hb]
    exact add_nonneg (hs.positive.gradientSq_nonneg f x) (mul_nonneg zero_le_two (hS x))
  refine ⟨b, hb, hn, ?_⟩
  intro e z hz
  obtain ⟨ε, hε, γ, T, hγ, hT, h⟩ :=
    hs.positive.exists_local_gradient_transport f e hz (hs.holomorphic e z hz)
  refine ⟨ε, hε, γ, T, hγ, hT, h, ?_⟩
  intro F G
  constructor
  · exact weighted_estimate (a := a) (ε := ε)
      (F := fun t ↦ f (e.val.symm (γ t)) + b)
      (R := fun t ↦ hs.positive.scalar (e.val.symm (γ t)))
      (fun _ _ ↦ hn _) (fun _ _ ↦ hS _)
      (fun t ht ↦ hs.potential_deriv hb e γ (h t ht).1 (h t ht).2.1)
  intro v
  refine weighted_estimate (a := a) (ε := ε)
    (F := fun t ↦ w.val e (γ t) ![T t v, I • T t v])
    (R := fun t ↦ hs.positive.ricci.val e (γ t) ![T t v, I • T t v])
    ?_ (fun t ht ↦ hR e _ (h t ht).1 _) ?_
  · intro t ht
    by_cases hv : T t v = 0
    · rw [hv, (w.val e (γ t)).map_coord_zero (0 : Fin 2) rfl]
    exact (hs.positive e _ (h t ht).1 _ hv).le
  intro t ht
  exact hs.metric_deriv e γ T (h t ht).1 (h t ht).2.1 (h t ht).2.2 v

end IsKahlerRicciShrinker
end LeanGeometry.Kahler
