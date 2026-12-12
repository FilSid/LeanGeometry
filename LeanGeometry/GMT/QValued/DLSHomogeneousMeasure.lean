module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Finite measures whose ball masses depend only on radius

For two such measures on the same space, Fubini on pairs at distance < r
gives equality of normalized ball masses. Restricting the first point to a
closed set and letting r decrease to zero yields equality of the normalized
measures. No topology on the symmetry group is needed.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {μ ν : Measure M} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem ball_mass_product (o : M)
    (hμ : ∀ x r, μ (ball x r) = μ (ball o r))
    (hν : ∀ x r, ν (ball x r) = ν (ball o r)) (r : ℝ) :
    ν (ball o r) * μ univ = μ (ball o r) * ν univ := by
  let A := {z : M × M | dist z.1 z.2 < r}
  have ha : MeasurableSet A := measurableSet_lt
    (measurable_fst.dist measurable_snd) measurable_const
  have he : (μ.prod ν) A = ν (ball o r) * μ univ := by
    rw [Measure.prod_apply ha,← lintegral_const]
    apply lintegral_congr
    intro x
    have hpre : Prod.mk x ⁻¹' A = ball x r := by ext y; simp [A,dist_comm x y]
    rw [hpre,hν]
  rw [← he,Measure.prod_apply_symm ha,← lintegral_const]
  exact lintegral_congr fun y => hμ y r

private theorem closed_mass_le (o : M) (hμ : ∀ x r, μ (ball x r) = μ (ball o r))
    (hν : ∀ x r, ν (ball x r) = ν (ball o r))
    (hp : ∀ r > 0, 0 < μ (ball o r)) {s : Set M} (hs : IsClosed s) :
    ν univ * μ s ≤ μ univ * ν s := by
  have ht := tendsto_measure_thickening_of_isClosed (μ := ν) ⟨1,one_pos,measure_ne_top _ _⟩ hs
  apply ge_of_tendsto (((ENNReal.continuous_const_mul (measure_ne_top μ univ)).tendsto _).comp ht)
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  change ν univ * μ s ≤ μ univ * ν (thickening r s)
  let A := {z : M × M | dist z.1 z.2 < r}
  have ha : MeasurableSet A := measurableSet_lt
    (measurable_fst.dist measurable_snd) measurable_const
  have he : ((μ.restrict s).prod ν) A = ν (ball o r) * μ s := by
    rw [Measure.prod_apply ha,← setLIntegral_const]
    apply lintegral_congr
    intro x
    have hpre : Prod.mk x ⁻¹' A = ball x r := by ext y; simp [A,dist_comm x y]
    rw [hpre,hν]
  have hb : ν (ball o r) * μ s ≤ μ (ball o r) * ν (thickening r s) := by
    rw [← he,Measure.prod_apply_symm ha,← setLIntegral_const,
      ← lintegral_indicator isOpen_thickening.measurableSet]
    apply lintegral_mono
    intro y
    change μ.restrict s (ball y r) ≤ _
    rw [Measure.restrict_apply measurableSet_ball]
    by_cases hy : y ∈ thickening r s
    · rw [indicator_of_mem hy,← hμ y r]
      exact measure_mono inter_subset_left
    rw [indicator_of_notMem hy]
    have hempty : ball y r ∩ s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx,hxs⟩
      exact hy (mem_thickening_iff.mpr ⟨x,hxs,(dist_comm y x).trans_lt hx⟩)
    rw [hempty,measure_empty]
  apply (ENNReal.mul_le_mul_iff_right (hp r hr).ne' (measure_ne_top _ _)).mp
  rw [← mul_assoc,← ball_mass_product o hμ hν r,mul_comm (ν (ball o r)),
    mul_assoc,← mul_assoc (μ (ball o r)),mul_comm (μ (ball o r)),mul_assoc]
  exact mul_le_mul_right hb _

/-- A finite Borel measure assigning positive mass to each ball, depending
only on the radius, is unique up to its total mass. -/
theorem dls_homogeneous_measure (o : M) (hμ : ∀ x r, μ (ball x r) = μ (ball o r))
    (hν : ∀ x r, ν (ball x r) = ν (ball o r))
    (hp : ∀ r > 0, 0 < μ (ball o r)) (hp' : ∀ r > 0, 0 < ν (ball o r)) :
    ν univ • μ = μ univ • ν := by
  let : IsFiniteMeasure (ν univ • μ) := ⟨by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩
  refine ext_of_generate_finite _ (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed)
    isPiSystem_isClosed ?_ ?_
  · intro s hs
    exact le_antisymm (closed_mass_le o hμ hν hp hs) (closed_mass_le o hν hμ hp' hs)
  · simp [Measure.smul_apply,mul_comm]

end LeanGeometry.QValued
