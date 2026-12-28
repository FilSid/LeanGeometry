module

import LeanGeometry.Geometry.Kahler.GradientMonotonicity
import Mathlib.Util.AssertNoSorry

/-! Local forward estimates for the same Hamilton shift, curve and transport. -/

open LeanGeometry.Kahler KAWA Complex Set
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, I • v]) :
    ∃ b : ℝ, (∀ x, hs.positive.gradientSq f x ≤ 2 * a * (f x + b)) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target →
      ∃ ε : ℝ, 0 < ε ∧ ∃ (γ : ℝ → V) (T : ℝ → V →L[ℂ] V),
        γ 0 = z ∧ T 0 = ContinuousLinearMap.id ℂ V ∧
        ∀ t ∈ Ico 0 ε, γ t ∈ e.val.target ∧
          HasDerivAt γ (hs.positive.chartGradient f e (γ t)) t ∧
          Real.exp (-2 * a * t) * (f (e.val.symm (γ t)) + b) ∈ Icc 0 (f (e.val.symm z) + b) ∧
          ∀ v, Real.exp (-2 * a * t) * w.val e (γ t) ![T t v, I • T t v] ∈
            Icc 0 (w.val e z ![v, I • v]) := by
  obtain ⟨b, hb, _, h⟩ := hs.exists_local_monotonicity hR
  refine ⟨b, ?_, ?_⟩
  · intro x
    rw [hb]
    exact le_add_of_nonneg_right (mul_nonneg zero_le_two
      (hs.positive.scalar_nonneg_of_ricci_nonneg hR x))
  intro e z hz
  obtain ⟨ε, hε, γ, T, hγ, hT, hflow, hF, hG⟩ := h e z hz
  refine ⟨ε, hε, γ, T, hγ, hT, ?_⟩
  intro t ht
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have htime : t ∈ Ioo (-ε) ε := ⟨h0.1.trans_le ht.1, ht.2⟩
  refine ⟨(hflow t htime).1, (hflow t htime).2.1, ⟨(hF.2 t htime).1, ?_⟩, ?_⟩
  · simpa only [hγ, mul_zero, Real.exp_zero, one_mul] using hF.1 h0 htime ht.1
  intro v
  refine ⟨((hG v).2 t htime).1, ?_⟩
  simpa only [hγ, hT, mul_zero, Real.exp_zero, one_mul, ContinuousLinearMap.id_apply] using
    (hG v).1 h0 htime ht.1

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.scalar_nonneg_of_ricci_nonneg
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_local_monotonicity
