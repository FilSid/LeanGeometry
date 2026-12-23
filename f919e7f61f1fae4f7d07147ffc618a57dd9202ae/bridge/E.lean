module
import LeanGeometry.Compat.Brakke.PaperLib
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Compat LeanGeometry.MeanCurvatureFlow.Brakke MeasureTheory Set
open scoped ENNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- This conversion of tests does not require finite dimension or a ≤ b.
example {f : E × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hn : ∀ p, 0 ≤ f p) (a b : ℝ) : IsTestOn univ a b f :=
  isTestOn_univ hf hc hn a b

-- The converse with the same representative is false, even on a nonempty slab.
example : IsTestOn (univ : Set E) 0 0 Prod.snd ∧ ¬ ∀ p : E × ℝ, 0 ≤ p.2 := by
  refine ⟨⟨?_, ∅, isCompact_empty, empty_subset _, ?_⟩, fun hn ↦ ?_⟩
  · exact fun _ hp ↦ ⟨contDiff_snd.contDiffAt, hp.2.1⟩
  · exact fun _ ht _ _ _ ↦ le_antisymm ht.2 ht.1
  · exact (show ¬ (0 : ℝ) ≤ -1 by norm_num) (hn (0, -1))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} {I : Set ℝ} {μ : ℝ → Measure E}

example (h : LeanGeometry.MeanCurvatureFlow.Brakke.IsIntegralBrakkeFlowOn m univ I μ) :
    MeasureTheory.IsIntegralBrakkeFlowOn m I μ :=
  toPaperLib_brakke h

-- The local witnesses control all integrability clauses before using the inequality.
example {V : ℝ → Measure (E × OpenGA.Grassmannian E m)} {H : ℝ → E → E}
    (h : WithCurvature m univ I μ V H) {a b : ℝ} (hab : a ≤ b) (hi : Icc a b ⊆ I)
    {f : E × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (hn : ∀ p, 0 ≤ f p) :
    let g := fun t x ↦ -‖H t x‖ ^ 2 * f (x, t) + fderiv ℝ (fun y ↦ f (y, t)) x (H t x)
      + deriv (fun s ↦ f (x, s)) t
    Integrable (fun x ↦ f (x, a)) (μ a) ∧ Integrable (fun x ↦ f (x, b)) (μ b) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), Integrable (g t) (μ t)) ∧
      IntegrableOn (fun t ↦ ∫ x, g t x ∂μ t) (Icc a b) ∧
      (∫ x, f (x, b) ∂μ b) - (∫ x, f (x, a) ∂μ a) ≤ ∫ t in Icc a b, ∫ x, g t x ∂μ t :=
  h.test a b hab hi f (isTestOn_univ hf hc hn a b)

-- On a singleton time domain even a nonzero atom is possible in positive dimension.
-- The chosen joint measures are identically zero, so μ = weight V cannot hold everywhere.
example (hm : 0 < m) (hd : Module.finrank ℝ E = m + 1) (t₀ : ℝ) (x : E) :
    WithCurvature m univ {t₀} (fun _ ↦ Measure.dirac x) (fun _ ↦ 0) (fun _ _ ↦ 0) ∧
    MeasureTheory.IsIntegralBrakkeFlowOn m {t₀} (fun _ ↦ Measure.dirac x) ∧
    Measure.dirac x ≠ LeanGeometry.GMT.Varifold.weight (0 : Measure (E × OpenGA.Grassmannian E m)) := by
  have h : WithCurvature m univ {t₀} (fun _ ↦ Measure.dirac x) (fun _ ↦ 0) (fun _ _ ↦ 0) := by
    refine ⟨hm, hd, isOpen_univ, ordConnected_singleton, by simp, ?_, measurable_const,
      ?_, ?_, ?_, ?_⟩
    · exact fun _ _ ↦ aestronglyMeasurable_const
    · simp
    · intro a b _ K _ _
      exact ⟨1, ENNReal.one_lt_top, fun _ _ ↦ prob_le_one⟩
    · simp
    · intro a b hab hi f _
      have ha : a = t₀ := hi (left_mem_Icc.mpr hab)
      have hb : b = t₀ := hi (right_mem_Icc.mpr hab)
      subst a b
      simp [SatisfiesInequality]
      exact integrable_dirac (by simp)
  refine ⟨h, toPaperLib_brakke ⟨_, _, h⟩, ?_⟩
  intro he
  have he' := congrArg (fun ν : Measure E ↦ ν univ) he
  simp [LeanGeometry.GMT.Varifold.weight] at he'

assert_no_sorry LeanGeometry.Compat.isTestOn_univ
assert_no_sorry LeanGeometry.Compat.toPaperLib_brakke
#print axioms LeanGeometry.Compat.isTestOn_univ
#print axioms LeanGeometry.Compat.toPaperLib_brakke
#print axioms MeasureTheory.isIntegralBrakkeFlowOn_iff
