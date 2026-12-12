module

public import LeanGeometry.GMT.QValued.DLSTraceChart
public import LeanGeometry.GMT.QValued.DLSBoundaryDirichlet
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Surface measure on the image of a flat boundary

The parametrization and the tangential projection give opposite measure
inequalities. This transfers null sets and square-integrability in both
directions without identifying Hausdorff measure with a normalized Lebesgue
measure, or assuming smoothness of the graph.
-/

public section
noncomputable section
namespace LeanGeometry.QValued.DLSTraceChart
open MeasureTheory Set
open scoped NNReal ENNReal

variable {n : ℕ} (c : DLSTraceChart n)

theorem measurableEmbedding_boundary : MeasurableEmbedding c.boundary :=
  c.lip_boundary.continuous.measurableEmbedding
    (Function.LeftInverse.injective (g := c.project) c.project_boundary)

theorem boundaryMeasure_eq : dlsBoundaryMeasure c.domain =
    (μH[(n : ℝ)]).restrict (range c.boundary) := by
  simp only [dlsBoundaryMeasure,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,c.frontier_domain]

private theorem haar_tangential (n : ℕ) :
    (μH[(n : ℝ)] : Measure (Source n)).IsAddHaarMeasure := by
  have h : Module.finrank ℝ (Source n) = n := by simp [Source]
  simpa only [h] using
    (inferInstance : (μH[(Module.finrank ℝ (Source n) : ℝ)] : Measure (Source n)).IsAddHaarMeasure)

/-- An upper surface measure bound by tangential volume in this chart. -/
theorem boundaryMeasure_le_map :
    ∃ k : ℝ≥0∞, k ≠ ∞ ∧ dlsBoundaryMeasure c.domain ≤ k • volume.map c.boundary := by
  let μ : Measure (Source n) := μH[(n : ℝ)]
  have : μ.IsAddHaarMeasure := haar_tangential n
  let C := μ.addHaarScalarFactor volume
  refine ⟨(c.K : ℝ≥0∞)^n * C,by finiteness,Measure.le_iff.mpr fun s hs => ?_⟩
  rw [c.boundaryMeasure_eq,Measure.restrict_apply hs,← image_preimage_eq_inter_range,
    Measure.smul_apply,smul_eq_mul,Measure.map_apply c.measurableEmbedding_boundary.measurable hs]
  refine (c.lip_boundary.hausdorffMeasure_image_le (Nat.cast_nonneg n) _).trans ?_
  rw [ENNReal.rpow_natCast,mul_assoc]
  have h : μ = C • (volume : Measure (Source n)) :=
    Measure.isAddLeftInvariant_eq_smul μ volume
  have hc : μ (c.boundary ⁻¹' s) = (C : ℝ≥0∞) * volume (c.boundary ⁻¹' s) := by
    rw [h,Measure.smul_apply,Measure.nnreal_smul_coe_apply]
  exact le_of_eq (congrArg ((c.K : ℝ≥0∞)^n * ·) hc)

/-- The projection onto tangential coordinates gives the reverse estimate. -/
theorem map_le_boundaryMeasure :
    ∃ k : ℝ≥0∞, k ≠ ∞ ∧ volume.map c.boundary ≤ k • dlsBoundaryMeasure c.domain := by
  let μ : Measure (Source n) := μH[(n : ℝ)]
  have : μ.IsAddHaarMeasure := haar_tangential n
  let C := (volume : Measure (Source n)).addHaarScalarFactor μ
  refine ⟨(C : ℝ≥0∞) * (c.K : ℝ≥0∞)^n,by finiteness,Measure.le_iff.mpr fun s hs => ?_⟩
  rw [Measure.map_apply c.measurableEmbedding_boundary.measurable hs,Measure.smul_apply,smul_eq_mul,
    c.boundaryMeasure_eq,Measure.restrict_apply hs,mul_assoc]
  have h : (volume : Measure (Source n)) = C • μ :=
    Measure.isAddLeftInvariant_eq_smul volume μ
  rw [h,Measure.smul_apply,Measure.nnreal_smul_coe_apply]
  apply mul_le_mul_right
  have hi : c.boundary ⁻¹' s ⊆ c.project '' (s ∩ range c.boundary) :=
    fun x hx => ⟨c.boundary x,⟨hx,mem_range_self x⟩,c.project_boundary x⟩
  have hl := c.lip_project.hausdorffMeasure_image_le (Nat.cast_nonneg n) (s ∩ range c.boundary)
  rw [ENNReal.rpow_natCast] at hl
  exact (measure_mono hi).trans hl

/-- No measurability hypothesis on the predicate is needed. -/
theorem ae_boundary_iff (P : Source (n+1) → Prop) :
    (∀ᵐ y ∂dlsBoundaryMeasure c.domain, P y) ↔ ∀ᵐ x ∂volume, P (c.boundary x) := by
  obtain ⟨_,_,h₁⟩ := c.boundaryMeasure_le_map
  obtain ⟨_,_,h₂⟩ := c.map_le_boundaryMeasure
  rw [← c.measurableEmbedding_boundary.ae_map_iff]
  exact ⟨fun h => (Measure.absolutelyContinuous_of_le_smul h₂).ae_le h,
    fun h => (Measure.absolutelyContinuous_of_le_smul h₁).ae_le h⟩

theorem memLp_boundary_iff (f : Source (n+1) → ℝ) (p : ℝ≥0∞) :
    MemLp f p (dlsBoundaryMeasure c.domain) ↔ MemLp (f ∘ c.boundary) p volume := by
  obtain ⟨_,hk₁,h₁⟩ := c.boundaryMeasure_le_map
  obtain ⟨_,hk₂,h₂⟩ := c.map_le_boundaryMeasure
  rw [← c.measurableEmbedding_boundary.memLp_map_measure_iff]
  exact ⟨MemLp.of_measure_le_smul hk₂ h₂,MemLp.of_measure_le_smul hk₁ h₁⟩

/-- Transport a tangential L² function to the surface, using the projection
to define a representative on the whole ambient space. -/
theorem memLp_boundary {f : Source n → ℝ} (hf : MemLp f 2 volume) :
    MemLp (f ∘ c.project) 2 (dlsBoundaryMeasure c.domain) := by
  rw [c.memLp_boundary_iff]
  simpa only [Function.comp_def,c.project_boundary] using hf

end LeanGeometry.QValued.DLSTraceChart
