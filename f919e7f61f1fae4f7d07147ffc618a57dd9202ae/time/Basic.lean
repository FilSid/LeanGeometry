module
public import LeanGeometry.MeanCurvatureFlow.Brakke.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Util.AssertNoSorry

open LeanGeometry.MeanCurvatureFlow.Brakke LeanGeometry.GMT.Varifold MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace TimeReview

/-- All three contributions are nonzero. Check the directional derivative,
the time derivative, the unaveraged norm square and signs independently. -/
theorem scalar_formula :
    integrand (fun _ _ : ℝ ↦ -2) (fun p ↦ p.1 + 3 * p.2) 1 2 = -19 := by
  have hx : HasDerivAt (fun y : ℝ ↦ y + 3 * 1) 1 2 := (hasDerivAt_id' _).add_const _
  have ht : HasDerivAt (fun s : ℝ ↦ 2 + 3 * s) 3 1 := by
    simpa using (((hasDerivAt_id' (1 : ℝ)).const_mul 3).const_add 2)
  rw [integrand, fderiv_eq_deriv_mul, hx.deriv, ht.deriv]
  norm_num [Real.norm_eq_abs]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ} {U : Set E} {I : Set ℝ}
  {μ : ℝ → Measure E}

/-- Restrict to one exceptional time and still recover local finiteness. -/
theorem singleton_mass (flow : IsIntegralBrakkeFlowOn m U I μ) (s : ℝ) (hs : s ∈ I)
    {K : Set E} (cpt : IsCompact K) (inside : K ⊆ U) : μ s K < ⊤ := by
  have onPoint : IsIntegralBrakkeFlowOn m U (Icc s s) μ :=
    flow.mono ordConnected_Icc (by simpa using hs)
  obtain ⟨_, _, h⟩ := onPoint
  exact h.finite (left_mem_Icc.mpr le_rfl) cpt inside

/-- Infinite mass at the only time passes any purely a.e.-in-time
condition on that interval. The all-times mass condition excludes it. -/
theorem infinite_atom_excluded (s : ℝ) (x : E) (hx : x ∈ U) :
    ¬ IsIntegralBrakkeFlowOn m U (Icc s s)
      (fun _ ↦ (⊤ : ℝ≥0∞) • Measure.dirac x) := by
  intro h
  have bound := singleton_mass h s (left_mem_Icc.mpr le_rfl)
    isCompact_singleton (singleton_subset_iff.mpr hx)
  simp at bound

/-- A single curvature works on all slabs and a single varifold at each
good time works for all vector fields, before a choice of scalar test. -/
theorem unpack (flow : IsIntegralBrakkeFlowOn m U I μ) :
    ∃ H : ℝ → E → E, Measurable (Function.uncurry H) ∧
      (∀ᵐ t ∂volume.restrict I, ∃ V : Measure (E × OpenGA.Grassmannian E m),
        IsIntegralOn U V ∧ μ t = weight V ∧ LocallyIntegrableOn (H t) U (μ t) ∧
        (∀ X, IsTestFieldOn U X →
          firstVariation V X = -(∫ x, ⟪H t x, X x⟫_ℝ ∂μ t)) ∧
        ∀ᵐ p ∂V, p.2.projection (H t p.1) = 0) ∧
      ∀ a b, a ≤ b → Icc a b ⊆ I → ∀ φ, IsTestOn U a b φ →
        Integrable (fun x ↦ φ (x,a)) (μ a) ∧ Integrable (fun x ↦ φ (x,b)) (μ b) ∧
        (∀ᵐ t ∂volume.restrict (Icc a b), Integrable (integrand H φ t) (μ t)) ∧
        IntegrableOn (fun t ↦ ∫ x, integrand H φ t x ∂μ t) (Icc a b) ∧
        (∫ x, φ (x,b) ∂μ b) - (∫ x, φ (x,a) ∂μ a) ≤
          (∫ t in Icc a b, ∫ x, integrand H φ t x ∂μ t) := by
  obtain ⟨V, H, h⟩ := flow
  refine ⟨H, h.measurableCurvature, ?_, h.test⟩
  filter_upwards [h.slices] with t ht
  refine ⟨V t, ht.1, ht.2.1, ?_, ?_, ht.2.2.2⟩
  · rw [ht.2.1]
    exact ht.2.2.1.2.1
  · intro X hX
    rw [ht.2.1]
    exact (ht.2.2.1.2.2 hX).2

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The signed inequality alone could accept equal divergent endpoints
on a singleton. The predicate explicitly excludes them. -/
theorem divergent_endpoints {s : ℝ} {H : ℝ → E → E} (bad : μ s univ = ⊤) :
    ¬ SatisfiesInequality μ H s s (fun _ ↦ 1) := by
  intro test
  have hfin := (integrable_const_iff_isFiniteMeasure one_ne_zero).mp test.1
  exact (ne_of_lt hfin.measure_univ_lt_top) bad

#print axioms scalar_formula
#print axioms infinite_atom_excluded
#print axioms unpack
#print axioms divergent_endpoints
end TimeReview

assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.IsIntegralBrakkeFlowOn
#print axioms LeanGeometry.MeanCurvatureFlow.Brakke.IsIntegralBrakkeFlowOn

assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.IsIntegralBrakkeFlowOn.mono
#print axioms LeanGeometry.MeanCurvatureFlow.Brakke.IsIntegralBrakkeFlowOn.mono

assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.IsTestOn
#print axioms LeanGeometry.MeanCurvatureFlow.Brakke.IsTestOn

assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.SatisfiesInequality
#print axioms LeanGeometry.MeanCurvatureFlow.Brakke.SatisfiesInequality

assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.WithCurvature
#print axioms LeanGeometry.MeanCurvatureFlow.Brakke.WithCurvature

assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.WithCurvature.finite
#print axioms LeanGeometry.MeanCurvatureFlow.Brakke.WithCurvature.finite

assert_no_sorry LeanGeometry.MeanCurvatureFlow.Brakke.integrand
#print axioms LeanGeometry.MeanCurvatureFlow.Brakke.integrand
