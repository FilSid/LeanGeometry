module

import OpenGALib.GeometricMeasureTheory.Varifold.Atomic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Util.AssertNoSorry

/-! The joint topology sees the plane, even when all spatial tests agree. -/

open Filter MeasureTheory OpenGA OpenGA.Varifold Topology
open scoped CompactlySupported

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {k : ℕ}

example {V : ℕ → Varifold E k} {W : Varifold E k}
    (h : ∀ ψ : C_c(E × Grassmannian E k, ℝ),
      Tendsto (fun n => (V n).testIntegral ψ) atTop (𝓝 (W.testIntegral ψ)))
    (φ : C_c(E, ℝ)) :
    Tendsto (fun n => ∫ x, φ x ∂(V n).weightMeasure) atTop
      (𝓝 (∫ x, φ x ∂W.weightMeasure)) :=
  tendsto_weightMeasure_integral (tendsto_iff_testIntegral.mpr h) φ

example {p : ℕ → E × Grassmannian E k} {q : E × Grassmannian E k}
    (h : Tendsto p atTop (𝓝 q)) (φ : C_c(E, ℝ)) :
    Tendsto (fun n => ∫ x, φ x ∂(dirac (p n).1 (p n).2).weightMeasure)
      atTop (𝓝 (φ q.1)) := by
  have hj : Tendsto (fun n => dirac (p n).1 (p n).2) atTop (𝓝 (dirac q.1 q.2)) :=
    (continuous_dirac.tendsto q).comp h
  simpa only [weightMeasure_dirac, integral_dirac] using tendsto_weightMeasure_integral hj φ

-- The two coordinate lines give equal spatial weights at the origin.
private abbrev Space := EuclideanSpace ℝ (Fin 2)

example : ∃ V W : Varifold Space 1, V.weightMeasure = W.weightMeasure ∧ V ≠ W ∧
    ¬ Tendsto (fun _ : ℕ => V) atTop (𝓝 W) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let line (i : Fin 2) : Grassmannian Space 1 :=
    ⟨ℝ ∙ b i, finrank_span_singleton (b.orthonormal.ne_zero i)⟩
  have h : line 0 ≠ line 1 := by
    intro heq
    have hm : b 0 ∈ (line 1).plane := heq ▸ (Submodule.mem_span_singleton_self (b 0))
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
    have hi := congrArg (fun v : Space => v 0) ha
    simp [b] at hi
  have hne := dirac_ne_of_plane_ne (0 : Space) h
  exact ⟨dirac 0 (line 0), dirac 0 (line 1), by simp, hne,
    fun ht => hne (tendsto_nhds_unique tendsto_const_nhds ht)⟩

assert_no_sorry OpenGA.Varifold.tendsto_iff_testIntegral
assert_no_sorry OpenGA.Varifold.tendsto_weightMeasure_integral
assert_no_sorry OpenGA.Varifold.continuous_dirac
assert_no_sorry OpenGA.Varifold.dirac_ne_of_plane_ne
