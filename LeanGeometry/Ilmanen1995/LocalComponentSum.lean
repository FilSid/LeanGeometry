module

public import LeanGeometry.Ilmanen1995.IntegerWeightBalance
import all LeanGeometry.Ilmanen1995.IntegerWeightBalance
import Mathlib.Tactic.Positivity

/-! # Local sums of marked measures and exact sheet counts from integer densities -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] {p z : E} {a r b s u δ : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {U : Set E}

/-- The total marked measure is a sum of regular component measures
plus a positive exterior remainder vanishing over the indicated region. -/
@[expose] public def IsLocalComponentSum (Z : Measure (SurfaceVarifoldPoint E))
    {n : ℕ} (L : Fin n → Measure (SurfaceVarifoldPoint E)) (D : Set E) : Prop :=
  (∀ j, (L j).Regular) ∧ ∃ R : Measure (SurfaceVarifoldPoint E), R.Regular ∧
    (∑ j, L j) + R = Z ∧ R (Prod.fst ⁻¹' D) = 0

namespace IsLocalComponentSum

public theorem le (h : IsLocalComponentSum W V U) (j : Fin m) : V j ≤ W := by
  obtain ⟨_,R,_,rfl,_⟩ := h
  exact (Finset.single_le_sum (f := V) (fun _ _ ↦ bot_le) (Finset.mem_univ j)).trans
    (le_add_of_nonneg_right bot_le)

public theorem support_subset (h : IsLocalComponentSum W V U) (j : Fin m) :
    (surfaceVarifoldMass (V j)).support ⊆ (surfaceVarifoldMass W).support :=
  Measure.support_mono (Measure.map_mono (h.le j) measurable_fst)

public theorem restrict (h : IsLocalComponentSum W V U) :
    W.restrict (Prod.fst ⁻¹' U) = ∑ j, (V j).restrict (Prod.fst ⁻¹' U) := by
  obtain ⟨_,R,_,rfl,hR⟩ := h
  ext B hB
  rw [Measure.restrict_apply hB,add_apply,sum_apply,
    measure_mono_null inter_subset_right hR,add_zero,sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (Measure.restrict_apply hB).symm

public theorem mass (h : IsLocalComponentSum W V U)
    {B : Set E} (hm : MeasurableSet B) (hb : B ⊆ U) :
    surfaceVarifoldMass W B = ∑ j, surfaceVarifoldMass (V j) B := by
  obtain ⟨_,R,_,rfl,hR⟩ := h
  simp only [surfaceVarifoldMass,Measure.map_apply measurable_fst hm,add_apply,sum_apply,
    measure_mono_null (preimage_mono hb) hR,add_zero]

variable [BorelSpace E]

private theorem local_ratio (h : IsLocalComponentSum W V U) (hz : U ∈ 𝓝 z) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      (surfaceVarifoldMass W).real (Metric.ball z r) / (Real.pi*r^2) =
        ∑ j, (surfaceVarifoldMass (V j)).real (Metric.ball z r) / (Real.pi*r^2) := by
  obtain ⟨a,ha,hsa⟩ := Metric.mem_nhds_iff.mp hz
  filter_upwards [Ioo_mem_nhdsGT ha] with r hr
  let := h.1
  have hf (j : Fin m) : surfaceVarifoldMass (V j) (Metric.ball z r) ≠ ⊤ := by
    let := isFiniteMeasureOnCompacts_surfaceVarifoldMass (V j)
    exact ne_top_of_le_ne_top (isCompact_closedBall z r).measure_lt_top.ne
      (measure_mono Metric.ball_subset_closedBall)
  simp only [Measure.real,← Finset.sum_div,
    h.mass Metric.isOpen_ball.measurableSet ((Metric.ball_subset_ball hr.2.le).trans hsa),
    ENNReal.toReal_sum (fun j _ ↦ hf j)]

omit [BorelSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem zero_ratio {Z : Measure E} (h : z ∉ Z.support) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Z.real (Metric.ball z r) / (Real.pi*r^2) = 0 := by
  obtain ⟨B,hB,h0⟩ := Measure.notMem_support_iff_exists.mp h
  obtain ⟨a,ha,hsa⟩ := Metric.mem_nhds_iff.mp hB
  filter_upwards [Ioo_mem_nhdsGT ha] with r hr
  rw [Measure.real,measure_mono_null ((Metric.ball_subset_ball hr.2.le).trans hsa) h0,
    ENNReal.toReal_zero,zero_div]

/-- An integer total density and a small enough cumulative upper
slack force unit densities and the exact number of component supports.
The index distinguishes coincident sheets. -/
public theorem count_of_integer_density (h : IsLocalComponentSum W V U)
    (hz : U ∈ 𝓝 z) {n : ℕ}
    (ht : Tendsto (fun r ↦ (surfaceVarifoldMass W).real (Metric.ball z r) / (Real.pi*r^2))
      (𝓝[>] 0) (𝓝 (n:ℝ)))
    (hl : ∀ j, z ∈ (surfaceVarifoldMass (V j)).support → ∀ u < 1,
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        u < (surfaceVarifoldMass (V j)).real (Metric.ball z r) / (Real.pi*r^2))
    (hd : 0 ≤ δ) (hδ : (m:ℝ)*δ < 1)
    (hu : ∀ j, ∀ᶠ r : ℝ in 𝓝[>] 0,
      (surfaceVarifoldMass (V j)).real (Metric.ball z r) ≤ Real.pi*(1+δ)*r^2) :
    n = Nat.card {j // z ∈ (surfaceVarifoldMass (V j)).support} ∧
      ∀ j, z ∈ (surfaceVarifoldMass (V j)).support →
        Tendsto (fun r ↦ (surfaceVarifoldMass (V j)).real (Metric.ball z r) / (Real.pi*r^2))
          (𝓝[>] 0) (𝓝 1) := by
  refine ComponentWeights.count (fun j ↦ z ∈ (surfaceVarifoldMass (V j)).support)
    (f := fun r j ↦ (surfaceVarifoldMass (V j)).real (Metric.ball z r) / (Real.pi*r^2))
    (ht.congr' (h.local_ratio hz)) hl ?_ (fun _ ↦ zero_ratio) hd hδ
  intro j _
  filter_upwards [self_mem_nhdsWithin,hu j] with r hr hi
  rw [div_le_iff₀ (mul_pos Real.pi_pos (sq_pos_of_pos (show 0 < r from hr))),
    ← mul_assoc,mul_comm (1+δ)]
  exact hi

end IsLocalComponentSum

end LeanGeometry.Ilmanen1995
