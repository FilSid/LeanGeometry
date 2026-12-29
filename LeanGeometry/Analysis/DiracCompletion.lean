module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Normed.Operator.Compact.Estimate

/-!
# Graph completion of a Dirac operator

The smooth source and target carry their original norms. Complete the source in
the graph norm by taking the completion of the graph in the product. The first
projection is compact under a Rellich hypothesis, so Peetre's estimate gives
closed range for the second projection. No closability assumption is needed.
-/

public section
namespace LeanGeometry.DiracCompletion

open UniformSpace ContinuousLinearMap

noncomputable section

variable {S T : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup T] [NormedSpace ℂ T] (D : S →ₗ[ℂ] T)

/-- Send a section to its graph in the completed graph norm. -/
def graphMap : S →ₗ[ℂ] Completion D.graph :=
  (Completion.toComplL : D.graph →L[ℂ] Completion D.graph).toLinearMap.comp
    ((LinearMap.id.prod D).codRestrict D.graph fun _ ↦ rfl)

theorem norm_graphMap (x : S) : ‖graphMap D x‖ = max ‖x‖ ‖D x‖ := by
  change ‖((⟨(x, D x), rfl⟩ : D.graph) : Completion D.graph)‖ = _
  rw [Completion.norm_coe, ← Submodule.norm_coe, Prod.norm_def]

theorem denseRange_graphMap : DenseRange (graphMap D) := by
  intro x
  refine closure_mono ?_ (Completion.denseRange_coe x)
  rintro _ ⟨⟨⟨s, t⟩, h⟩, rfl⟩
  change t = D s at h
  subst t
  exact ⟨s, rfl⟩

/-- The continuous realization of the operator on the completed graph. -/
def operator : Completion D.graph →L[ℂ] Completion T :=
  ((snd ℂ S T).comp D.graph.subtypeL).completion

@[simp] theorem operator_graphMap (x : S) :
    operator D (graphMap D x) = (D x : Completion T) :=
  completion_apply_coe ((snd ℂ S T).comp D.graph.subtypeL) ⟨(x, D x), rfl⟩

/-- The map forgetting the derivative in the completed graph. -/
def forget : Completion D.graph →L[ℂ] Completion S :=
  ((fst ℂ S T).comp D.graph.subtypeL).completion

@[simp] theorem forget_graphMap (x : S) :
    forget D (graphMap D x) = (x : Completion S) :=
  completion_apply_coe ((fst ℂ S T).comp D.graph.subtypeL) ⟨(x, D x), rfl⟩

/-- Total boundedness in the original norm gives compactness after completion. -/
theorem isCompactOperator_forget
    (hrel : TotallyBounded {x : S | ‖x‖ ≤ 1 ∧ ‖D x‖ ≤ 1}) :
    IsCompactOperator (forget D) := by
  let K := closure (((↑) : S → Completion S) '' {x : S | ‖x‖ ≤ 1 ∧ ‖D x‖ ≤ 1})
  have hc : IsCompact K :=
    (hrel.image (Completion.uniformContinuous_coe S)).closure.isCompact_of_isClosed isClosed_closure
  refine (isCompactOperator_iff_image_ball_subset_compact
    (𝕜₁ := ℂ) (𝕜₂ := ℂ) (M₁ := Completion D.graph) (forget D).toLinearMap one_pos).mpr
    ⟨K, hc, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h : 1 ≤ ‖x‖ ∨ forget D x ∈ K := by
    clear hx
    induction x using (denseRange_graphMap D).induction_on with
    | hp =>
      exact (isClosed_le continuous_const (continuous_norm (E := Completion D.graph))).union
        (hc.isClosed.preimage (forget D).continuous)
    | ih s =>
      rw [norm_graphMap, forget_graphMap]
      rcases le_total 1 (max ‖s‖ ‖D s‖) with hs | hs
      · exact .inl hs
      · exact .inr (subset_closure ⟨s, max_le_iff.mp hs, rfl⟩)
  rw [Metric.mem_ball] at hx
  exact h.resolve_left (not_le.mpr ((dist_zero_right x) ▸ hx))

/-- A dense image on the original domain becomes a surjection by Peetre's lemma. -/
theorem surjective_operator (hd : DenseRange D)
    (hrel : TotallyBounded {x : S | ‖x‖ ≤ 1 ∧ ‖D x‖ ≤ 1}) :
    Function.Surjective (operator D) := by
  have hbound (x : Completion D.graph) : ‖x‖ ≤ 1 * ‖operator D x‖ + ‖forget D x‖ := by
    induction x using (denseRange_graphMap D).induction_on with
    | hp =>
      exact isClosed_le (continuous_norm (E := Completion D.graph))
        ((continuous_const.mul (operator D).continuous.norm).add (forget D).continuous.norm)
    | ih s =>
      rw [operator_graphMap, forget_graphMap, norm_graphMap, Completion.norm_coe,
        Completion.norm_coe, one_mul]
      exact max_le (le_add_of_nonneg_left (norm_nonneg _)) (le_add_of_nonneg_right (norm_nonneg _))
  have hc := (operator D).isClosed_range_of_compact_estimate
    (E := Completion D.graph) (F := Completion T) (G := Completion S) (𝕜 := ℂ)
    (C := 1) (K := forget D) (isCompactOperator_forget D hrel) hbound
  have h : DenseRange (((↑) : T → Completion T) ∘ D) :=
    Completion.denseRange_coe.comp hd (Completion.uniformContinuous_coe T).continuous
  intro y
  exact h.induction_on (p := fun z ↦ z ∈ (operator D).range) y hc
    fun x ↦ ⟨graphMap D x, operator_graphMap D x⟩

/-- Coercivity modulo the constants identifies the kernel even after completion. -/
theorem ker_operator {e : S} (he : D e = 0)
    (hcoer : ∃ C : ℝ, ∀ x, ∃ z : ℂ, ‖x - z • e‖ ≤ C * ‖D x‖) :
    (operator D).ker = ℂ ∙ graphMap D e := by
  obtain ⟨C, hC⟩ := hcoer
  let L := ℂ ∙ graphMap D e
  have hbound (x : Completion D.graph) :
      Metric.infDist x (L : Set (Completion D.graph)) ≤ max C 1 * ‖operator D x‖ := by
    induction x using (denseRange_graphMap D).induction_on with
    | hp =>
      exact isClosed_le (Metric.continuous_infDist_pt _)
        (continuous_const.mul (operator D).continuous.norm)
    | ih s =>
      obtain ⟨z, hz⟩ := hC s
      have hzL : z • graphMap D e ∈ L := Submodule.mem_span_singleton.mpr ⟨z, rfl⟩
      refine (Metric.infDist_le_dist_of_mem hzL).trans ?_
      rw [dist_eq_norm, ← map_smul, ← map_sub (graphMap D) s (z • e), norm_graphMap,
        map_sub, map_smul, he, smul_zero, sub_zero, operator_graphMap, Completion.norm_coe]
      refine max_le (hz.trans ?_) ?_
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      · exact le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _)
  apply le_antisymm
  · intro x hx
    have hb := hbound x
    change operator D x = 0 at hx
    rw [hx, norm_zero, mul_zero] at hb
    exact (L.isClosed_of_finiteDimensional.mem_iff_infDist_zero ⟨0, L.zero_mem⟩).mpr
      (le_antisymm hb Metric.infDist_nonneg)
  · rw [Submodule.span_singleton_le_iff_mem]
    change operator D (graphMap D e) = 0
    rw [operator_graphMap, he, Completion.coe_zero]


/-- A bounded commutator before completion gives an action on the completed graph
whose commutator with the realized operator factors through the compact forgetful map. -/
theorem exists_lift (hrel : TotallyBounded {x : S | ‖x‖ ≤ 1 ∧ ‖D x‖ ≤ 1})
    (A : S →L[ℂ] S) (B : T →L[ℂ] T)
    (hcomm : ∃ C : ℝ, ∀ x, ‖D (A x) - B (D x)‖ ≤ C * ‖x‖) :
    ∃ F : Completion D.graph →L[ℂ] Completion D.graph,
      (∀ x, F (graphMap D x) = graphMap D (A x)) ∧
      IsCompactOperator ((operator D).comp F - B.completion.comp (operator D)) := by
  obtain ⟨C, hC⟩ := hcomm
  let R := (D.comp A.toLinearMap - B.toLinearMap.comp D).mkContinuous C hC
  have hR (x : S) : R x = D (A x) - B (D x) := rfl
  let f := (fst ℂ S T).comp D.graph.subtypeL
  let g := (snd ℂ S T).comp D.graph.subtypeL
  let P := (A.comp f).prod (R.comp f + B.comp g)
  have hP (x : D.graph) : P x ∈ D.graph := by
    change R x.val.1 + B x.val.2 = D (A x.val.1)
    rw [hR, (D.mem_graph_iff _).mp x.property, sub_add_cancel]
  let F := (P.codRestrict D.graph hP).completion
  have hF (x : S) : F (graphMap D x) = graphMap D (A x) := by
    change (P.codRestrict D.graph hP).completion (⟨(x, D x), rfl⟩ : D.graph) = _
    rw [completion_apply_coe]
    apply congrArg ((↑) : D.graph → Completion D.graph)
    apply Subtype.ext
    change (A x, R x + B (D x)) = (A x, D (A x))
    rw [hR, sub_add_cancel]
  refine ⟨F, hF, ?_⟩
  have hfactor : (operator D).comp F - B.completion.comp (operator D) =
      R.completion.comp (forget D) := by
    apply ContinuousLinearMap.ext
    intro x
    induction x using (denseRange_graphMap D).induction_on with
    | hp => exact isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
    | ih s =>
      rw [_root_.sub_apply, comp_apply, comp_apply, comp_apply, hF, operator_graphMap,
        operator_graphMap, forget_graphMap, completion_apply_coe, completion_apply_coe,
        hR, Completion.coe_sub]
  rw [hfactor]
  exact IsCompactOperator.continuous_comp (M₁ := Completion D.graph) (f := forget D)
    (isCompactOperator_forget D hrel) R.completion.continuous

end
end LeanGeometry.DiracCompletion
