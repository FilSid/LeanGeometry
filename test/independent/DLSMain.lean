import LeanGeometry
import Mathlib.Util.AssertNoSorry

/-!
Run `lake env lean -DwarningAsError=true test/independent/DLSMain.lean`
after building the public library. These examples check the five results
in the introduction directly through the root import. The checks below
them correspond to the 47 rows of the paper checklist.
-/

noncomputable section
namespace LeanGeometryTests.DLSMain

open LeanGeometry.QValued MeasureTheory Set TopologicalSpace Bornology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {m n Q : ℕ}

/- Proposition 0.4 -/
example {B : Type*} [MeasurableSpace B]
    [MeasurableSpace (Sym (Source n) Q)] [BorelSpace (Sym (Source n) Q)]
    (f : B → Sym (Source n) Q) (hf : Measurable f) :
    ∃ g : Fin Q → B → Source n, (∀ i, Measurable (g i)) ∧
      ∀ x, (List.ofFn (fun i => g i x) : Multiset (Source n)) = (f x).val :=
  measurable_selection f hf

/- Theorem 0.8 -/
example {U : Opens (Source (m+1))} {g : Source (m+1) → Sym (Source n) Q}
    (h : IsDLSLipschitzDomain U) (hb : IsBounded (U : Set (Source (m+1))))
    (hg : MemMetricSobolev U 2 g) :
    ∃ (f a : Source (m+1) → Sym (Source n) Q) (D : ℝ), MemMetricSobolev U 2 f ∧
      HasSobolevTrace U g a ∧ HasSobolevTrace U f a ∧ IsDirMinimizing U f ∧
      HasDirichletEnergy U f D ∧ ∀ (v b : Source (m+1) → Sym (Source n) Q) (E : ℝ),
        HasDirichletEnergy U v E → HasSobolevTrace U v b → b =ᵐ[dlsBoundaryMeasure U] a →
          D ≤ E :=
  dls_theorem_0_8 h hb hg

/- Theorem 0.9 -/
example (d q : ℕ) [NeZero d] [NeZero q] :
    ∃ α : ℝ≥0, 0 < α ∧ (d = 2 → (α:ℝ) = 1 / (q:ℝ)) ∧
      ∀ (k : ℕ) [NeZero k] {U : Opens (Source d)} {f : Source d → Sym (Source k) q},
        IsDirMinimizing U f → DLSInteriorHolder U f α :=
  dls_theorem_0_9 d q

/- Theorem 0.11 -/
example [NeZero n] [NeZero Q] {U : Opens (Source m)}
    {f : Source m → Sym (Source n) Q} (hf : IsDirMinimizing U f) :
    IsClosed ((Subtype.val : U → Source m) ⁻¹' dlsSingularSet U f) ∧
      (m = 2 → (dlsSingularSet U f).Countable) ∧
      (3 ≤ m → dimH (dlsSingularSet U f) ≤ (m:ℝ≥0∞) - 2) :=
  dls_theorem_0_11_all hf

/- Theorem 0.12 -/
example [NeZero n] [NeZero Q] {U : Opens (Source 2)}
    {f : Source 2 → Sym (Source n) Q} (hf : IsDirMinimizing U f) :
    IsClosed ((Subtype.val : U → Source 2) ⁻¹' dlsSingularSet U f) ∧
      IsDiscrete (dlsSingularSet U f) ∧ dimH (dlsSingularSet U f) = 0 ∧
      ∀ K : Set (Source 2), IsCompact K → K ⊆ (U : Set (Source 2)) →
        (K ∩ dlsSingularSet U f).Finite :=
  dls_theorem_0_12 hf

end LeanGeometryTests.DLSMain

-- 0.4
assert_no_sorry LeanGeometry.QValued.measurable_selection
#print axioms LeanGeometry.QValued.measurable_selection

-- 0.8
assert_no_sorry LeanGeometry.QValued.dls_theorem_0_8
#print axioms LeanGeometry.QValued.dls_theorem_0_8

-- 0.9
assert_no_sorry LeanGeometry.QValued.dls_theorem_0_9
#print axioms LeanGeometry.QValued.dls_theorem_0_9

-- 0.11
assert_no_sorry LeanGeometry.QValued.dls_theorem_0_11
#print axioms LeanGeometry.QValued.dls_theorem_0_11
assert_no_sorry LeanGeometry.QValued.dls_theorem_0_11_all
#print axioms LeanGeometry.QValued.dls_theorem_0_11_all

-- 0.12
assert_no_sorry LeanGeometry.QValued.dls_theorem_0_12
#print axioms LeanGeometry.QValued.dls_theorem_0_12

-- 1.5
assert_no_sorry LeanGeometry.QValued.dls_proposition_1_5
#print axioms LeanGeometry.QValued.dls_proposition_1_5

-- 1.7
assert_no_sorry LeanGeometry.QValued.dls_theorem_1_7
#print axioms LeanGeometry.QValued.dls_theorem_1_7

-- 1.8
assert_no_sorry LeanGeometry.QValued.dls_lemma_1_8
#print axioms LeanGeometry.QValued.dls_lemma_1_8

-- 2.4
assert_no_sorry LeanGeometry.QValued.dls_theorem_2_4
#print axioms LeanGeometry.QValued.dls_theorem_2_4

-- 2.5
assert_no_sorry LeanGeometry.QValued.dls_proposition_2_5
#print axioms LeanGeometry.QValued.dls_proposition_2_5
assert_no_sorry LeanGeometry.QValued.dls_proposition_2_5_open
#print axioms LeanGeometry.QValued.dls_proposition_2_5_open
assert_no_sorry LeanGeometry.QValued.dls_proposition_2_5_counterexample
#print axioms LeanGeometry.QValued.dls_proposition_2_5_counterexample

-- 2.7
assert_no_sorry LeanGeometry.QValued.dls_corollary_2_7_open
#print axioms LeanGeometry.QValued.dls_corollary_2_7_open

-- 2.8
assert_no_sorry LeanGeometry.QValued.HasApproxQFDerivAt.comp
#print axioms LeanGeometry.QValued.HasApproxQFDerivAt.comp
assert_no_sorry LeanGeometry.QValued.HasApproxQFDerivAt.map_iff
#print axioms LeanGeometry.QValued.HasApproxQFDerivAt.map_iff
assert_no_sorry LeanGeometry.QValued.HasApproxQFDerivAt.symmetric_comp
#print axioms LeanGeometry.QValued.HasApproxQFDerivAt.symmetric_comp
assert_no_sorry LeanGeometry.QValued.dls_proposition_2_8_counterexample
#print axioms LeanGeometry.QValued.dls_proposition_2_8_counterexample

-- 2.10
assert_no_sorry LeanGeometry.QValued.IsDLSLipschitzDomain.trace_exists_at
#print axioms LeanGeometry.QValued.IsDLSLipschitzDomain.trace_exists_at
assert_no_sorry LeanGeometry.QValued.HasSobolevTraceAt.unique
#print axioms LeanGeometry.QValued.HasSobolevTraceAt.unique
assert_no_sorry LeanGeometry.QValued.dls_proposition_2_10_embedding
#print axioms LeanGeometry.QValued.dls_proposition_2_10_embedding
assert_no_sorry LeanGeometry.QValued.DLSWeakConvergence.trace_closed
#print axioms LeanGeometry.QValued.DLSWeakConvergence.trace_closed
assert_no_sorry LeanGeometry.QValued.dls_proposition_2_10_mixed
#print axioms LeanGeometry.QValued.dls_proposition_2_10_mixed
assert_no_sorry LeanGeometry.QValued.dls_mixed_trace_counterexample
#print axioms LeanGeometry.QValued.dls_mixed_trace_counterexample
assert_no_sorry LeanGeometry.QValued.dls_weak_trace_counterexample
#print axioms LeanGeometry.QValued.dls_weak_trace_counterexample

-- 2.11
assert_no_sorry LeanGeometry.QValued.dls_proposition_4_6
#print axioms LeanGeometry.QValued.dls_proposition_4_6
assert_no_sorry LeanGeometry.QValued.dls_proposition_2_11_iii_corrected
#print axioms LeanGeometry.QValued.dls_proposition_2_11_iii_corrected
assert_no_sorry LeanGeometry.QValued.dls_supercritical_embedding
#print axioms LeanGeometry.QValued.dls_supercritical_embedding
assert_no_sorry LeanGeometry.QValued.dls_endpoint_no_subsequence_open
#print axioms LeanGeometry.QValued.dls_endpoint_no_subsequence_open

-- 2.12
assert_no_sorry LeanGeometry.QValued.dls_proposition_2_12
#print axioms LeanGeometry.QValued.dls_proposition_2_12
assert_no_sorry LeanGeometry.QValued.dls_proposition_2_12_euclidean
#print axioms LeanGeometry.QValued.dls_proposition_2_12_euclidean
assert_no_sorry LeanGeometry.QValued.dls_poincare_bounded_counterexample
#print axioms LeanGeometry.QValued.dls_poincare_bounded_counterexample

-- 2.14
assert_no_sorry LeanGeometry.QValued.dls_proposition_2_14_corrected
#print axioms LeanGeometry.QValued.dls_proposition_2_14_corrected
assert_no_sorry LeanGeometry.QValued.dls_proposition_2_14_uniform_counterexample
#print axioms LeanGeometry.QValued.dls_proposition_2_14_uniform_counterexample

-- 2.15
assert_no_sorry LeanGeometry.QValued.dls_lemma_2_15_all
#print axioms LeanGeometry.QValued.dls_lemma_2_15_all

-- 2.16
assert_no_sorry LeanGeometry.QValued.dls_corollary_2_16_all
#print axioms LeanGeometry.QValued.dls_corollary_2_16_all

-- 2.17
assert_no_sorry LeanGeometry.QValued.dls_proposition_2_17
#print axioms LeanGeometry.QValued.dls_proposition_2_17
assert_no_sorry LeanGeometry.QValued.dls_dirichlet_of_frame
#print axioms LeanGeometry.QValued.dls_dirichlet_of_frame

-- 2.20
assert_no_sorry LeanGeometry.QValued.dls_proposition_2_20
#print axioms LeanGeometry.QValued.dls_proposition_2_20

-- 3.1
assert_no_sorry LeanGeometry.QValued.dls_inner_variation
#print axioms LeanGeometry.QValued.dls_inner_variation
assert_no_sorry LeanGeometry.QValued.dls_outer_variation
#print axioms LeanGeometry.QValued.dls_outer_variation

-- 3.2
assert_no_sorry LeanGeometry.QValued.dls_proposition_3_2
#print axioms LeanGeometry.QValued.dls_proposition_3_2
assert_no_sorry LeanGeometry.QValued.dls_ae_tangential_energy
#print axioms LeanGeometry.QValued.dls_ae_tangential_energy

-- 3.5
assert_no_sorry LeanGeometry.QValued.dls_proposition_3_5
#print axioms LeanGeometry.QValued.dls_proposition_3_5

-- 3.6
assert_no_sorry LeanGeometry.QValued.dls_proposition_3_6
#print axioms LeanGeometry.QValued.dls_proposition_3_6

-- 3.9
assert_no_sorry LeanGeometry.QValued.dls_theorem_3_9
#print axioms LeanGeometry.QValued.dls_theorem_3_9
assert_no_sorry LeanGeometry.QValued.dls_theorem_3_9_endpoint
#print axioms LeanGeometry.QValued.dls_theorem_3_9_endpoint

-- 3.10
assert_no_sorry LeanGeometry.QValued.dls_proposition_3_10_planar
#print axioms LeanGeometry.QValued.dls_proposition_3_10_planar
assert_no_sorry LeanGeometry.QValued.dls_proposition_3_10_uniform
#print axioms LeanGeometry.QValued.dls_proposition_3_10_uniform
assert_no_sorry LeanGeometry.QValued.dls_formula_3_22_counterexample
#print axioms LeanGeometry.QValued.dls_formula_3_22_counterexample
assert_no_sorry LeanGeometry.QValued.dls_proposition_3_10_line_counterexample
#print axioms LeanGeometry.QValued.dls_proposition_3_10_line_counterexample

-- 3.12
assert_no_sorry LeanGeometry.QValued.dls_lemma_3_12
#print axioms LeanGeometry.QValued.dls_lemma_3_12
assert_no_sorry LeanGeometry.QValued.dls_lemma_3_12_trace
#print axioms LeanGeometry.QValued.dls_lemma_3_12_trace
assert_no_sorry LeanGeometry.QValued.dls_lemma_3_12_interior
#print axioms LeanGeometry.QValued.dls_lemma_3_12_interior

-- 3.15
assert_no_sorry LeanGeometry.QValued.dls_theorem_3_15
#print axioms LeanGeometry.QValued.dls_theorem_3_15
assert_no_sorry LeanGeometry.QValued.dls_theorem_3_15_closed
#print axioms LeanGeometry.QValued.dls_theorem_3_15_closed
assert_no_sorry LeanGeometry.QValued.dls_theorem_3_15_counterexample
#print axioms LeanGeometry.QValued.dls_theorem_3_15_counterexample

-- 3.16
assert_no_sorry LeanGeometry.QValued.dls_corollary_3_16
#print axioms LeanGeometry.QValued.dls_corollary_3_16
assert_no_sorry LeanGeometry.QValued.dls_formula_3_41_trace
#print axioms LeanGeometry.QValued.dls_formula_3_41_trace
assert_no_sorry LeanGeometry.QValued.dls_formula_3_41_counterexample
#print axioms LeanGeometry.QValued.dls_formula_3_41_counterexample

-- 3.18
assert_no_sorry LeanGeometry.QValued.dls_log_height_derivative
#print axioms LeanGeometry.QValued.dls_log_height_derivative
assert_no_sorry LeanGeometry.QValued.dls_formula_3_42_counterexample
#print axioms LeanGeometry.QValued.dls_formula_3_42_counterexample
assert_no_sorry LeanGeometry.QValued.dls_corollary_3_18
#print axioms LeanGeometry.QValued.dls_corollary_3_18
assert_no_sorry LeanGeometry.QValued.dls_corollary_3_18_trace
#print axioms LeanGeometry.QValued.dls_corollary_3_18_trace

-- 3.19
assert_no_sorry LeanGeometry.QValued.dls_theorem_3_19
#print axioms LeanGeometry.QValued.dls_theorem_3_19
assert_no_sorry LeanGeometry.QValued.dls_representative_blowup
#print axioms LeanGeometry.QValued.dls_representative_blowup

-- 3.20
assert_no_sorry LeanGeometry.QValued.dls_proposition_3_20
#print axioms LeanGeometry.QValued.dls_proposition_3_20

-- 3.22
assert_no_sorry LeanGeometry.QValued.dls_proposition_3_22
#print axioms LeanGeometry.QValued.dls_proposition_3_22
assert_no_sorry LeanGeometry.QValued.dls_proposition_3_22_planar
#print axioms LeanGeometry.QValued.dls_proposition_3_22_planar
assert_no_sorry LeanGeometry.QValued.dls_proposition_3_22_line
#print axioms LeanGeometry.QValued.dls_proposition_3_22_line

-- 3.23
assert_no_sorry LeanGeometry.QValued.dls_lemma_3_23_a
#print axioms LeanGeometry.QValued.dls_lemma_3_23_a
assert_no_sorry LeanGeometry.QValued.dls_lemma_3_23_b
#print axioms LeanGeometry.QValued.dls_lemma_3_23_b
assert_no_sorry LeanGeometry.QValued.dls_lemma_3_23_b_counterexample
#print axioms LeanGeometry.QValued.dls_lemma_3_23_b_counterexample

-- 3.24
assert_no_sorry LeanGeometry.QValued.dls_lemma_3_24
#print axioms LeanGeometry.QValued.dls_lemma_3_24

-- 4.1
assert_no_sorry LeanGeometry.QValued.dls_proposition_4_1
#print axioms LeanGeometry.QValued.dls_proposition_4_1

-- 4.2
assert_no_sorry LeanGeometry.QValued.dls_proposition_4_2
#print axioms LeanGeometry.QValued.dls_proposition_4_2

-- 4.3
assert_no_sorry LeanGeometry.QValued.dls_proposition_4_3
#print axioms LeanGeometry.QValued.dls_proposition_4_3
assert_no_sorry LeanGeometry.QValued.dls_partition_sum_counterexample
#print axioms LeanGeometry.QValued.dls_partition_sum_counterexample

-- 4.4
assert_no_sorry LeanGeometry.QValued.dls_proposition_4_4
#print axioms LeanGeometry.QValued.dls_proposition_4_4
assert_no_sorry LeanGeometry.QValued.dls_proposition_4_4_counterexample
#print axioms LeanGeometry.QValued.dls_proposition_4_4_counterexample

-- 4.5
assert_no_sorry LeanGeometry.QValued.dls_proposition_4_5_iff
#print axioms LeanGeometry.QValued.dls_proposition_4_5_iff

-- 4.6 shares the embedding statement checked above.

-- 4.8
assert_no_sorry LeanGeometry.QValued.dls_proposition_4_8_corrected
#print axioms LeanGeometry.QValued.dls_proposition_4_8_corrected
assert_no_sorry LeanGeometry.QValued.dls_proposition_4_8_concentric_counterexample
#print axioms LeanGeometry.QValued.dls_proposition_4_8_concentric_counterexample

-- 4.9
assert_no_sorry LeanGeometry.QValued.dls_proposition_4_9
#print axioms LeanGeometry.QValued.dls_proposition_4_9

-- 4.10
assert_no_sorry LeanGeometry.QValued.dls_separable_banach_embedding
#print axioms LeanGeometry.QValued.dls_separable_banach_embedding

-- 4.11
assert_no_sorry LeanGeometry.QValued.dls_lemma_4_11
#print axioms LeanGeometry.QValued.dls_lemma_4_11

-- 4.12
assert_no_sorry LeanGeometry.QValued.dls_lemma_4_12_all
#print axioms LeanGeometry.QValued.dls_lemma_4_12_all
assert_no_sorry LeanGeometry.QValued.dls_lemma_4_12_pointwise
#print axioms LeanGeometry.QValued.dls_lemma_4_12_pointwise
assert_no_sorry LeanGeometry.QValued.dls_proposition_E_1
#print axioms LeanGeometry.QValued.dls_proposition_E_1
assert_no_sorry LeanGeometry.QValued.dls_lemma_E_2
#print axioms LeanGeometry.QValued.dls_lemma_E_2
assert_no_sorry LeanGeometry.QValued.dls_lemma_E_2_counterexample
#print axioms LeanGeometry.QValued.dls_lemma_E_2_counterexample

-- 5.1
assert_no_sorry LeanGeometry.QValued.dls_proposition_5_1
#print axioms LeanGeometry.QValued.dls_proposition_5_1
assert_no_sorry LeanGeometry.QValued.dls_proposition_5_1_ae
#print axioms LeanGeometry.QValued.dls_proposition_5_1_ae

-- 5.2
assert_no_sorry LeanGeometry.QValued.dls_proposition_5_2_corrected
#print axioms LeanGeometry.QValued.dls_proposition_5_2_corrected
assert_no_sorry LeanGeometry.QValued.dls_proposition_5_2_counterexample
#print axioms LeanGeometry.QValued.dls_proposition_5_2_counterexample

-- 5.3
assert_no_sorry LeanGeometry.QValued.dls_theorem_5_3_of_energy
#print axioms LeanGeometry.QValued.dls_theorem_5_3_of_energy
assert_no_sorry LeanGeometry.QValued.HasDLSBlowupLimit.planar_unique
#print axioms LeanGeometry.QValued.HasDLSBlowupLimit.planar_unique
