module

public import LeanGeometry.Bridges.Kahler.GlobalMonotonicity
public import LeanGeometry.Geometry.Kahler.ShrinkerRealSpeed
import LeanGeometry.Geometry.Kahler.GradientMovingCurve
import LeanGeometry.Geometry.Kahler.HomogeneousDifferential
import LeanGeometry.Geometry.Kahler.RescaledPotential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A moving-time differential inequality along unit speed curves

Along a curve of radius parameter t, run the rescaled flow at time
T + log(R/t)/a. Its clock contributes exactly the negative radial gradient
to the velocity. After subtracting the scaling term, Cauchy–Schwarz
therefore costs only the radial defect of the original potential.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Bundle Manifold Filter Set Real
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a b : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "L" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

/-- The clock decreases as the radius increases. -/
private theorem clock_deriv {T R t : ℝ} (ha : 0 < a) (ht : 0 < t) (hR : t ≤ R) :
    HasDerivAt (fun u ↦ T + log (R / u) / a) (-1 / (a * t)) t := by
  have hd := (((hasDerivAt_const t (log R)).sub (hasDerivAt_log ht.ne')).div_const a).const_add T
  rw [show (0 - t⁻¹) / a = -1 / (a * t) by field_simp; ring] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  simp only [Pi.sub_apply, log_div (ht.trans_le hR).ne' (ne_of_gt hu)]

private theorem velocity_defect (hw : IsPositiveForm w)
    (hen : ∀ x, hw.gradientSq f x ≤ 2 * a * (f x + b)) (ha : 0 < a)
    {t : ℝ} (ht : 0 < t) (x : X) (u : E) (hu : realMetricAt w x u u = 1) :
    let e := achart V x
    let z := e.val x
    let v := S u
    let Q := hw.chartGradient f e z
    let p := fderiv ℝ (f ∘ e.val.symm) z v
    let D := v + (-1 / (a * t)) • Q
    w.val e z ![D, Complex.I • D] ≤ 1 + 2 * (f x + b) / (a * t ^ 2) - 2 * p / (a * t) := by
  intro e z v Q p D
  let Y := L Q
  let r := -1 / (a * t)
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz : z ∈ e.val.target := e.val.map_source hx
  have hY : S Y = Q := (L).symm_apply_apply _
  let g : E →L[ℝ] E →L[ℝ] ℝ := realMetricPairing (w.val e z)
  change g u u = 1 at hu
  have hq : g Y Y ≤ 2 * a * (f x + b) := by
    unfold g
    rw [realMetricPairing_apply, hY]
    rw [← hw.gradientSq_apply f e hz, e.val.left_inv hx]
    exact hen x
  have hp : g Y u = p := by
    unfold g
    rw [realMetricPairing_apply, hY]
    exact hw.chartGradient_pairing f e hz v
  have hp' : g u Y = p := (realMetricAt_symm w x u Y).trans hp
  have hd : S (u + r • Y) = D := by
    rw [map_add, map_smul, hY]
  have hm : g (u + r • Y) (u + r • Y) = 1 + 2 * r * p + r ^ 2 * g Y Y := by
    simp only [map_add, map_smul, add_apply, smul_apply, hu, hp, hp', smul_eq_mul]
    ring
  unfold g at hm
  rw [realMetricPairing_apply, hd] at hm
  refine hm.trans_le ((add_le_add_right (mul_le_mul_of_nonneg_left hq (sq_nonneg r)) _).trans_eq ?_)
  dsimp only [r]
  field_simp
  ring

variable [T3Space X]

/-- On every unit speed curve the derivative of the normalized potential
has squared error controlled by the *original* radial defect. -/
theorem IsKahlerRicciShrinker.rescaled_potential_radial_bound (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (hen : ∀ x, hs.positive.gradientSq f x ≤ 2 * a * (f x + b))
    (Φ : Flow ℝ X) (hΦ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    {γ : ℝ → X} {t T R : ℝ} (ht : 0 < t) (htR : t ≤ R) (hT : 0 ≤ T)
    (hγ : MDifferentiableAt 𝓘(ℝ) J γ t)
    (hu : realMetricAt w (γ t) (mfderiv 𝓘(ℝ) J γ t 1) (mfderiv 𝓘(ℝ) J γ t 1) = 1) :
    let P (x : X) := f x + b
    let F (s : ℝ) (x : X) := exp (-2 * a * s) * P (Φ s x)
    let s (u : ℝ) := T + log (R / u) / a
    ∃ p d : ℝ, HasDerivAt (P ∘ γ) p t ∧ HasDerivAt (fun u ↦ F (s u) (γ u)) d t ∧
      (d - 2 * F (s t) (γ t) / t) ^ 2 ≤
        2 * a * P (γ t) * (1 + 2 * P (γ t) / (a * t ^ 2) - 2 * p / (a * t)) := by
  intro P F s
  have ha := hs.scale_pos
  have hs0 : 0 ≤ s t := add_nonneg hT
    (div_nonneg (log_nonneg ((one_le_div ht).mpr htR)) ha.le)
  let e := achart V (γ t)
  let z := e.val (γ t)
  let U : E := mfderiv 𝓘(ℝ) J γ t 1
  let v := S U
  let Q := hs.positive.chartGradient f e z
  let H := F (s t) ∘ e.val.symm
  let D := v + (-1 / (a * t)) • Q
  have hx : γ t ∈ e.val.source := mem_chart_source _ _
  have hz : z ∈ e.val.target := e.val.map_source hx
  have he : HasDerivAt (L ∘ e.val ∘ γ) U t := by
    have h := hγ.hasMFDerivAt.2
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h
    exact h.hasDerivAt
  have hd : HasDerivAt (e.val ∘ γ) v t := by
    have h := (S).hasFDerivAt.comp_hasDerivAt t he
    rw [← Function.comp_assoc, ContinuousLinearEquiv.symm_comp_self, Function.id_comp] at h
    exact h
  have hf := ((smooth_in_chart f e hz).differentiableAt (by simp)).hasFDerivAt
  have heq : ∀ᶠ u in 𝓝 t, e.val.symm (e.val (γ u)) = γ u := by
    filter_upwards [hγ.continuousAt.eventually (e.val.open_source.eventually_mem hx)] with u hu
    exact e.val.left_inv hu
  refine ⟨fderiv ℝ (f ∘ e.val.symm) z v, fderiv ℝ H z D + 2 * F (s t) (γ t) / t,
    ((hf.comp_hasDerivAt t hd).add_const b).congr_of_eventuallyEq ?_, ?_, ?_⟩
  · filter_upwards [heq] with u hu
    exact congrArg P hu.symm
  · have hm := hs.positive.hasDerivAt_rescaled_potential_curve f Φ hΦ a b e
      (clock_deriv (T := T) ha ht htR) hd hz (fun q ↦ hreg (s t) e q z hz)
    change HasDerivAt (fun u ↦ F (s u) (e.val.symm (e.val (γ u))))
      (fderiv ℝ H z D - -1 / (a * t) * (2 * a * F (s t) (e.val.symm (e.val (γ t))))) t at hm
    rw [e.val.left_inv hx, show ∀ d l : ℝ, d - -1 / (a * t) * (2 * a * l) =
      d + 2 * l / t by intros; field_simp; ring] at hm
    exact hm.congr_of_eventuallyEq (heq.mono fun u hu ↦ congrArg (F (s u)) hu.symm)
  rw [add_sub_cancel_right]
  let q := achart V (Φ (s t) (e.val.symm z))
  have hq : Φ (s t) (e.val.symm z) ∈ q.val.source := mem_chart_source _ _
  have hc : Continuous (Φ (s t)) := Φ.continuous continuous_const continuous_id
  have h1 : F (s t) (e.val.symm z) ≤ P (e.val.symm z) := by
    dsimp only [F, P]
    rw [neg_mul, neg_mul, exp_neg]
    exact (inv_mul_le_iff₀ (exp_pos _)).2
      (hs.positive.potential_le_exp_mul f Φ hΦ hen _ hs0)
  have h2 (y : V) : exp (-2 * a * s t) * pullbackPairing w (Φ (s t)) e z y
      (Complex.I • y) ≤ w.val e z ![y, Complex.I • y] := by
    simpa only [mul_zero, exp_zero, one_mul, pullbackPairing_zero w Φ e hz] using
      (hs.antitone_rescaled_pullbackPairing hR Φ hΦ hreg e hz y).1 hs0
  have hh := (hs.positive.rescaled_differential_le f ha.le (exp_pos (-2 * a * s t)).le
    hen hc e q hz hq ((hreg _ e q z hz hq).1.differentiableAt two_ne_zero) h1 h2).2 D
  have hl : e.val.symm z = γ t := e.val.left_inv hx
  rw [hl] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (velocity_defect hs.positive hen ha ht (γ t) U hu)
    ((hs.positive.gradientSq_nonneg f _).trans (hen _)))

end LeanGeometry.Kahler
