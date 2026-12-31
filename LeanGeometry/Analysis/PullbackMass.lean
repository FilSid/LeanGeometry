module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Prod
import LeanGeometry.Geometry.Kahler.PrimitiveEstimate
import LeanGeometry.Geometry.Kahler.PrimitiveVolumeError
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! # Total mass under a flow with integrable divergence

In Xu–Zhang §4 the first moment of f controls the absolute integral
of the pulled back divergence at every time. This gives Fubini and
the fundamental theorem of calculus along almost every orbit, with
no uniform bound on the Jacobians and no differentiation under an integral.
-/

public section
namespace LeanGeometry

open MeasureTheory Set Function Filter
open Real (exp exp_pos)
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {Φ : ℝ → X → X} {J : ℝ → X → ℝ} {f : X → ℝ} {κ : ℝ}

/-- The change in mass is the time integral of the pulled back divergence.
The change of variables at each time controls both the signed integrand
and its absolute value. The time maps need only be jointly measurable. -/
theorem pullback_mass_identity
    (hΦ : Measurable (uncurry Φ)) (hJ : Measurable (uncurry J))
    (hn : ∀ s x, 0 ≤ J s x)
    (hmap : ∀ s, (μ.withDensity (fun x ↦ ENNReal.ofReal (J s x))).map (Φ s) = μ)
    (hd : ∀ s x, HasDerivAt (fun r ↦ J r x) ((κ - 2 * f (Φ s x)) * J s x) s)
    (hm : Measurable f) (hf : Integrable f μ) {t : ℝ} (ht : 0 ≤ t) :
    let D := fun s x ↦ (κ - 2 * f (Φ s x)) * J s x
    Integrable (uncurry D) ((volume.restrict (Ioc 0 t)).prod μ) ∧
      IntervalIntegrable (fun s ↦ ∫ x, D s x ∂μ) volume 0 t ∧
      0 = (∫ x, J t x - 1 ∂μ) ∧
      (∫ x, J t x - 1 ∂μ) = (∫ s in 0..t, ∫ x, D s x ∂μ) ∧
      (∫ s in 0..t, ∫ x, D s x ∂μ) = t * (κ * μ.real univ - 2 * ∫ x, f x ∂μ) := by
  intro D
  have hp (s : ℝ) {g : X → ℝ} (hg : Integrable g μ) :
      Integrable (fun x ↦ g (Φ s x) * J s x) μ ∧
      (∫ x, g (Φ s x) * J s x ∂μ) = ∫ x, g x ∂μ := by
    have hΦs : Measurable (Φ s) := hΦ.comp (measurable_const.prodMk measurable_id)
    have hJs : Measurable (J s) := hJ.comp (measurable_const.prodMk measurable_id)
    simpa only [mul_comm (J s _)] using Kahler.integral_mul_of_map_density hΦs
      hJs.aemeasurable (Eventually.of_forall (hn s)) (hmap s) hg
  have hmass (s : ℝ) : Integrable (J s) μ ∧ (∫ x, J s x ∂μ) = ∫ _ : X, (1 : ℝ) ∂μ := by
    simpa only [one_mul] using hp s (integrable_const (1 : ℝ))
  let g := fun x ↦ κ - 2 * f x
  have hg : Integrable g μ := (integrable_const κ).sub (hf.const_mul 2)
  have hD : Measurable (uncurry D) :=
    (measurable_const.sub (measurable_const.mul (hm.comp hΦ))).mul hJ
  have hnorm (s : ℝ) : (∫ x, ‖D s x‖ ∂μ) = ∫ x, ‖g x‖ ∂μ := by
    simp only [D, norm_mul, Real.norm_of_nonneg (hn s _)]
    exact (hp s hg.norm).2
  have hi : Integrable (uncurry D) ((volume.restrict (Ioc 0 t)).prod μ) := by
    refine (integrable_prod_iff hD.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun s ↦ (hp s hg).1, ?_⟩
    simp only [uncurry_apply_pair, hnorm]
    exact integrable_const _
  refine ⟨hi, (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hi.integral_prod_left,
    ?_, ?_, ?_⟩
  · rw [integral_sub (hmass t).1 (integrable_const _), (hmass t).2, sub_self]
  · rw [intervalIntegral.integral_of_le ht, integral_integral_swap hi]
    calc
      _ = ∫ x, J t x - J 0 x ∂μ := by
        rw [integral_sub (hmass t).1 (integrable_const _),
          integral_sub (hmass t).1 (hmass 0).1, (hmass 0).2]
      _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [hi.prod_left_ae] with x hx
        rw [← intervalIntegral.integral_of_le ht]
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s x)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hx)).symm
  · have hs (s : ℝ) : (∫ x, D s x ∂μ) = ∫ x, g x ∂μ := (hp s hg).2
    simp only [hs, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    unfold g
    rw [integral_sub (integrable_const _) (hf.const_mul _), integral_const, smul_eq_mul,
      mul_comm _ κ, integral_const_mul]

/-- The first moment identifies the constant in the logarithmic derivative
of the pullback density on any finite space of nonzero mass. -/
theorem eq_two_mul_of_pullback_mass
    (hΦ : Measurable (uncurry Φ)) (hJ : Measurable (uncurry J))
    (hn : ∀ s x, 0 ≤ J s x)
    (hmap : ∀ s, (μ.withDensity (fun x ↦ ENNReal.ofReal (J s x))).map (Φ s) = μ)
    (hd : ∀ s x, HasDerivAt (fun r ↦ J r x) ((κ - 2 * f (Φ s x)) * J s x) s)
    (hm : Measurable f) (hf : Integrable f μ) {n : ℝ}
    (hmean : (∫ x, f x ∂μ) = n * μ.real univ) (hμ : μ ≠ 0) : κ = 2 * n := by
  obtain ⟨_, _, hz, ht, he⟩ := pullback_mass_identity hΦ hJ hn hmap hd hm hf zero_le_one
  have h := (hz.trans ht).trans he
  rw [one_mul, hmean, ← mul_assoc, ← sub_mul] at h
  let : NeZero μ := ⟨hμ⟩
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right measureReal_univ_ne_zero)

/-- For a volume with a character under pullback by a real flow, the density
`exp (-φ)` changes by `exp (κ * s + φ x - φ (Φ s x))`. Thus the derivative
of φ along the flow and the first moment determine the volume character.
The reference measure Ω need not be finite. -/
theorem eq_two_mul_of_volume_character [TopologicalSpace X] [BorelSpace X]
    {Ω : Measure X} {φ : X → ℝ} {n : ℝ} (Φ : Flow ℝ X)
    (hΩ : ∀ s, Ω.map (Φ (-s)) = ENNReal.ofReal (exp (κ * s)) • Ω)
    (hw : μ = Ω.withDensity (fun x ↦ ENNReal.ofReal (exp (-φ x))))
    (hφ : Measurable φ)
    (hd : ∀ x s, HasDerivAt (fun r ↦ φ (Φ r x)) (2 * f (Φ s x)) s)
    (hm : Measurable f) (hf : Integrable f μ)
    (hmean : (∫ x, f x ∂μ) = n * μ.real univ) (hμ : μ ≠ 0) : κ = 2 * n := by
  let J := fun s x ↦ exp (κ * s + φ x - φ (Φ s x))
  have hΦ : Measurable (uncurry ⇑Φ) := (Φ.continuous continuous_fst continuous_snd).measurable
  have hJ : Measurable (uncurry J) := Real.continuous_exp.measurable.comp
    (((measurable_const.mul measurable_fst).add (hφ.comp measurable_snd)).sub (hφ.comp hΦ))
  refine eq_two_mul_of_pullback_mass hΦ hJ (fun _ _ ↦ (exp_pos _).le) ?_ ?_ hm hf hmean hμ
  · intro s
    have hs (r : ℝ) : Measurable (Φ r) := (Φ.continuous_toFun _).measurable
    have hv : (Ω.withDensity (fun _ ↦ ENNReal.ofReal (exp (κ * s)))).map (Φ s) =
        ENNReal.ofReal 1 • Ω := by
      have hinv : Φ s ∘ Φ (-s) = id := by
        funext x
        rw [comp_apply, ← Φ.map_add, add_neg_cancel, Φ.map_zero_apply, id_eq]
      rw [withDensity_const, ← hΩ, Measure.map_map (hs _) (hs _), hinv, Measure.map_id,
        ENNReal.ofReal_one, one_smul]
    have hg : Measurable (fun x ↦ exp (-φ x)) := Real.continuous_exp.measurable.comp hφ.neg
    have hJs : Measurable (J s) := hJ.comp (measurable_const.prodMk measurable_id)
    have he := Kahler.map_density_mul_base (hs s) measurable_const
      (fun _ ↦ (exp_pos _).le) zero_le_one hv hg
    have heq : (fun x ↦ ENNReal.ofReal (exp (-φ x))) * (fun x ↦ ENNReal.ofReal (J s x)) =
        (fun x ↦ ENNReal.ofReal (exp (κ * s) * exp (-φ (Φ s x)))) := by
      funext x
      dsimp only [Pi.mul_apply, J]
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    rw [hw, ← withDensity_mul Ω hg.ennreal_ofReal hJs.ennreal_ofReal, heq]
    simpa only [one_mul] using he
  · intro s x
    have h := ((((hasDerivAt_id' s).const_mul κ).add_const (φ x)).sub (hd x s)).exp
    simpa only [J, Pi.sub_apply, mul_one, mul_comm (exp _)] using h

end LeanGeometry
