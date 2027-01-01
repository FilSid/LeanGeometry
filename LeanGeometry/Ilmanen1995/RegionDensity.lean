module

public import LeanGeometry.Ilmanen1995.AnnularIndexMass
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic.Positivity

/-! # The radial distribution of material area

Ilmanen (1995), Lemma 12. A regular traversal of a spherical cut implies
that this cut has zero area even when the surface has multiplicity.
Thus the mass of concentric open balls varies continuously.
-/

namespace LeanGeometry.Ilmanen1995

open Set Function MeasureTheory Metric Filter Topology
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- A regular traversal carries no two-dimensional Hausdorff area. -/
public theorem HasSliceWinding.hausdorff_image_zero {X : Type*} {F : X → E}
    {U : Set X} {Z : E →L[ℝ] ℂ} {q : E} {s T δ : ℝ} {γ : ℝ → X} {k : ℤ}
    (h : HasSliceWinding F U q Z s T δ γ k) : μHE[2] (F '' U) = 0 := by
  have hd : DifferentiableOn ℝ (F ∘ γ) (Ioc 0 T) :=
    fun t _ ↦ (differentiableAt_of_deriv_ne_zero (h.regular t)).differentiableWithinAt
  have hdim : (Module.finrank ℝ ℝ : ℝ) < ((2:ℕ) : ℝ) := by norm_num
  have hz := hd.hausdorffMeasure_image_eq_zero (Nat.cast_nonneg 2)
    (by rw [Real.hausdorffMeasure_of_finrank_lt hdim]; rfl)
  rw [← h.bijective.image_eq,image_image,Measure.euclideanHausdorffMeasure_def,
    smul_apply]
  exact (congrArg (_ • ·) hz).trans (smul_zero _)

namespace EmbeddedShrinkerChartAtlas

variable [FiniteDimensional ℝ E] (A : EmbeddedShrinkerChartAtlas E)
    {U : Set A.manifold} {q : E} {s : ℝ}

/-- Ambient measure counting precisely the material points in a region. -/
@[expose] public noncomputable def regionMeasure (U : Set A.manifold) : Measure E :=
  μHE[2].withDensity (fun z ↦ (Nat.card ↥(U ∩ A.immersion ⁻¹' {z}) : ℝ≥0∞))

/-- Taking a further material restriction by an ambient set agrees
with evaluating the region measure on that set. -/
public theorem regionMeasure_apply (U : Set A.manifold) {B : Set E} (hB : MeasurableSet B) :
    A.regionMeasure U B = A.regionMass (U ∩ A.immersion ⁻¹' B) := by
  let f := fun z ↦ (Nat.card ↥(U ∩ A.immersion ⁻¹' {z}) : ℝ≥0∞)
  have he : (fun z ↦ (Nat.card ↥((U ∩ A.immersion ⁻¹' B) ∩ A.immersion ⁻¹' {z}) : ℝ≥0∞)) =
      B.indicator f := by
    funext z
    rw [inter_assoc,← preimage_inter]
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz,inter_eq_right.mpr (singleton_subset_iff.mpr hz)]
    · have h0 : B ∩ {z} = ∅ := by ext w; simp; rintro h rfl; exact hz h
      rw [indicator_of_notMem hz,h0]
      simp
  unfold regionMass
  rw [he,withDensity_indicator hB,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,regionMeasure,withDensity_apply _ hB]

/-- Nullity of one regular cut for the counted measure. -/
public theorem regionMeasure_sphere_zero {Z : E →L[ℝ] ℂ} {T δ : ℝ} {γ : ℝ → A.manifold} {k : ℤ}
    (h : HasSliceWinding A.immersion (U ∩ A.immersion ⁻¹' sphere q s) q Z s T δ γ k) :
    A.regionMeasure U (sphere q s) = 0 := by
  rw [A.regionMeasure_apply _ isClosed_sphere.measurableSet,regionMass,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  refine (lintegral_congr_ae (g := fun _ ↦ 0) ?_).trans (by simp)
  have hall : ∀ᵐ z ∂μHE[2], z ∉ A.immersion '' (U ∩ A.immersion ⁻¹' sphere q s) :=
    ae_iff.mpr (by simp only [not_not]; exact h.hausdorff_image_zero)
  filter_upwards [hall] with z hz
  have he : (U ∩ A.immersion ⁻¹' sphere q s) ∩ A.immersion ⁻¹' {z} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    exact hz ⟨x,hx.1,hx.2⟩
  simp [he]

/-- The geometric area ratio on this material branch. -/
@[expose] public noncomputable def regionDensityRatio (U : Set A.manifold) (q : E) (s : ℝ) : ℝ :=
  (A.regionMeasure U (ball q s)).toReal / (Real.pi * s^2)

/-- Continuity at an interior radius needs only finiteness and the
absence of an atom there in the radial measure. -/
public theorem continuousAt_regionDensityRatio (hs : 0 < s) (hf : A.regionMass U ≠ ⊤)
    (hz : A.regionMeasure U (sphere q s) = 0) :
    ContinuousAt (A.regionDensityRatio U q) s := by
  let μ := A.regionMeasure U
  have hμ : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hf⟩
  have hm : ContinuousAt (fun t ↦ μ (ball q t)) s := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 s)
      measurableSet_ball (fun _ ↦ measurableSet_ball) ?_
    have hh : ∀ᵐ x ∂μ, dist x q ≠ s := ae_iff.mpr (by simpa [sphere] using hz)
    filter_upwards [hh] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · filter_upwards [lt_mem_nhds h] with t ht
      exact iff_of_true (mem_ball.mpr ht) (mem_ball.mpr h)
    · filter_upwards [gt_mem_nhds h] with t ht
      exact iff_of_false (mt mem_ball.mp ht.not_gt) (mt mem_ball.mp h.not_gt)
  have ht : ContinuousAt (fun t ↦ (μ (ball q t)).toReal) s :=
    (ENNReal.continuousAt_toReal (measure_ne_top μ (ball q s))).comp
      (f := fun t ↦ μ (ball q t)) hm
  exact ht.div (continuousAt_const.mul (continuousAt_id.pow 2)) (by positivity)

end EmbeddedShrinkerChartAtlas
end LeanGeometry.Ilmanen1995
