module

public import LeanGeometry.GMT.QValued.DLSFlatApproximation

/-! # Normal traces on the Euclidean half-space for 1 ≤ p < ∞

Reflect across the boundary and use the full-space trace estimate.
The normal error is controlled by the integral of the gradient along
the actual segment. Normal integrals on shrinking strips give locally
integrable envelopes tending to zero, including at p = 1.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Set Topology TauCeti TopologicalSpace
open scoped Distributions ENNReal Gradient

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
local notation "H" => WithLp 2 (ℝ × E)
local notation "U" => normalHalfSpace (E := E) 0
local notation "I" => Ioc (0 : ℝ) 1


private theorem lift_snd {P : E → Prop} (h : ∀ᵐ y ∂volume, P y) :
    ∀ᵐ z : H ∂volume, P z.ofLp.2 := by
  have h' : ∀ᵐ z : ℝ × E ∂volume, P z.2 := Measure.quasiMeasurePreserving_snd.ae h
  exact (WithLp.volume_preserving_ofLp ℝ E).quasiMeasurePreserving.ae h'

private theorem reflected_trace (hp : p ≠ ∞) (w : W1p volume U p) :
    ∃ a : E → ℝ, MemLp a p volume ∧ (eLpNorm a p volume).toReal ≤ 4 * ‖w‖ ∧
      ∀ᵐ z ∂volume.restrict (U : Set H), z.ofLp.1 < 1 →
        |W1p.valueL w z - a z.ofLp.2| ≤ ∫ s in Ioc 0 z.ofLp.1,
          ‖W1p.gradient (W1p.extendByReflectionL 0 w) (WithLp.toLp 2 (s,z.ofLp.2))‖ := by
  let v := W1p.extendByReflectionL 0 w
  obtain ⟨ha,hb,h⟩ := dls_flat_trace_ambient hp v
  have he : (W1p.value w : H → ℝ) =ᵐ[volume.restrict (U : Set H)] W1p.value v := by
    have h' := W1p.value_restrictL_ae (le_top (a := U)) v
    simp only [v,W1p.restrictL_extendByReflectionL] at h'
    exact h'
  refine ⟨_,ha,hb.trans (by linarith [W1p.norm_extendByReflectionL_le 0 w]),?_⟩
  filter_upwards [ae_restrict_mem (U).isOpen.measurableSet,he,ae_restrict_of_ae h]
    with z hz hez h' ht
  rw [W1p.valueL_apply,hez]
  exact h' ⟨(mem_normalHalfSpace 0 z).mp hz,ht.le⟩

private theorem gradient_agrees (w : W1p volume U p) :
    ∀ᵐ y ∂volume, ∀ᵐ t : ℝ ∂volume, 0 < t →
      W1p.gradient w (WithLp.toLp 2 (t,y)) =
        W1p.gradient (W1p.extendByReflectionL 0 w) (WithLp.toLp 2 (t,y)) := by
  have he := W1p.gradient_restrictL_ae (le_top (a := U)) (W1p.extendByReflectionL 0 w)
  rw [W1p.restrictL_extendByReflectionL] at he
  have h := (WithLp.volume_preserving_toLp ℝ E).quasiMeasurePreserving.ae
    (ae_imp_of_ae_restrict he)
  rw [Measure.volume_eq_prod] at h
  have h' := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)
  filter_upwards [h'] with y hy
  filter_upwards [hy] with t ht ht'
  exact ht ((mem_normalHalfSpace 0 _).mpr ht')

/-- Bounded half-space trace, including p = 1. The integral on the
right uses the gradient of the original half-space function. -/
theorem dls_flat_trace_bound {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (w : W1p volume (normalHalfSpace (E := Source n) 0) p) :
    ∃ a : Source n → ℝ, MemLp a p volume ∧ (eLpNorm a p volume).toReal ≤ 4 * ‖w‖ ∧
      ∀ᵐ z ∂volume.restrict (normalHalfSpace (E := Source n) 0 : Set (WithLp 2 (ℝ × Source n))),
        z.ofLp.1 < 1 → |W1p.valueL w z - a z.ofLp.2| ≤
          ∫ t in Ioc 0 z.ofLp.1, ‖W1p.gradient w (WithLp.toLp 2 (t,z.ofLp.2))‖ := by
  obtain ⟨a,ha,hb,h⟩ := reflected_trace hp w
  refine ⟨a,ha,hb,?_⟩
  filter_upwards [h,ae_restrict_of_ae (lift_snd (gradient_agrees w))] with z hz he ht
  apply (hz ht).trans_eq
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae he,ae_restrict_mem measurableSet_Ioc] with t hx hx'
  rw [hx hx'.1]

private theorem short_profile_mem (hp : p ≠ ∞) {G : H → H} (hg : MemLp G p volume)
    {r : ℝ} (hr : r ≤ 1) :
    MemLp (fun y => ∫ t in Ioc 0 r, ‖G (WithLp.toLp 2 (t,y))‖) p volume := by
  let A := {z : H | z.ofLp.1 ∈ Ioc 0 r}
  have hA : MeasurableSet A := measurableSet_Ioc.preimage
    (WithLp.prod_continuous_ofLp 2 ℝ E).fst.measurable
  have h := hg.indicator hA.nullMeasurableSet
  have hmem : MemLp (dlsFlatAverage (A.indicator G)) p volume :=
    (dls_flat_average_le hp h).trans_lt h.eLpNorm_lt_top
  apply hmem.ae_eq
  filter_upwards with y
  have he (t : ℝ) : ‖A.indicator G (WithLp.toLp 2 (t,y))‖ =
      (Ioc 0 r).indicator (fun s => ‖G (WithLp.toLp 2 (s,y))‖) t := by
    by_cases ht : t ∈ Ioc 0 r
    · rw [indicator_of_mem (show WithLp.toLp 2 (t,y) ∈ A from ht),indicator_of_mem ht]
    · rw [indicator_of_notMem (show WithLp.toLp 2 (t,y) ∉ A from ht),indicator_of_notMem ht,norm_zero]
  unfold dlsFlatAverage
  simp_rw [he]
  rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr (Ioc_subset_Ioc_right hr)]

omit [MeasurableSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem short_profile_tendsto {G : H → H} (y : E)
    (hg : IntegrableOn (fun t => G (WithLp.toLp 2 (t,y))) I volume) :
    Tendsto (fun k : ℕ => ∫ t in Ioc 0 (1/((k : ℝ)+1)), ‖G (WithLp.toLp 2 (t,y))‖)
      atTop (𝓝 0) := by
  let s := fun k : ℕ => Ioc 0 (1/((k : ℝ)+1))
  have hsub (k : ℕ) : s k ⊆ I :=
    Ioc_subset_Ioc_right (div_le_self zero_le_one (by simp))
  have hs (k : ℕ) : MeasurableSet (s k) := measurableSet_Ioc
  have ht : Tendsto ((volume.restrict I) ∘ s) atTop (𝓝 0) := by
    have he : ((volume.restrict I) ∘ s) = fun k : ℕ => ENNReal.ofReal (1/((k : ℝ)+1)) := by
      funext k
      rw [Function.comp_apply,Measure.restrict_apply (hs k),inter_eq_left.mpr (hsub k)]
      simp only [s,Real.volume_Ioc,sub_zero]
    rw [he]
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply (hg.norm.tendsto_setIntegral_nhds_zero (s := s) ht).congr'
  exact .of_forall fun k => by
    simp only [Measure.restrict_restrict (hs k),inter_eq_left.mpr (hsub k)]
    rfl

/-- A single Lᵖ trace for every finite Sobolev exponent, with locally
integrable errors tending to zero along almost all normal lines. -/
theorem dls_flat_trace_all {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (w : W1p volume (normalHalfSpace (E := Source n) 0) p) :
    ∃ a : Source n → ℝ, MemLp a p volume ∧ ∃ F : ℕ → Source n → ℝ,
      (∀ k, LocallyIntegrable (F k) volume) ∧
      (∀ᵐ y ∂volume, Tendsto (fun k => F k y) atTop (𝓝 0)) ∧
      ∀ k : ℕ, ∀ᵐ z ∂volume.restrict
        (normalHalfSpace (E := Source n) 0 : Set (WithLp 2 (ℝ × Source n))),
        z.ofLp.1 < 1/((k : ℝ)+1) → |W1p.valueL w z - a z.ofLp.2| ≤ F k z.ofLp.2 := by
  obtain ⟨a,ha,_,h⟩ := reflected_trace hp w
  let G := (W1p.gradient (W1p.extendByReflectionL 0 w) :
    WithLp 2 (ℝ × Source n) → WithLp 2 (ℝ × Source n))
  have hg : MemLp G p volume := by
    have hi := Lp.memLp (W1p.gradient (W1p.extendByReflectionL 0 w))
    simp only [Opens.coe_top,Measure.restrict_univ] at hi
    exact hi
  have hi := dls_slice_integrable hp hg
  let F (k : ℕ) (y : Source n) :=
    ∫ t in Ioc 0 (1/((k : ℝ)+1)), ‖G (WithLp.toLp 2 (t,y))‖
  have hr (k : ℕ) : 1/((k : ℝ)+1) ≤ 1 := div_le_self zero_le_one (by simp)
  refine ⟨a,ha,F,fun k => (short_profile_mem hp hg (hr k)).locallyIntegrable Fact.out,
    hi.mono (fun y hy => short_profile_tendsto y hy),fun k => ?_⟩
  filter_upwards [h,ae_restrict_of_ae (lift_snd hi)] with z hz he ht
  apply (hz (ht.trans_le (hr k))).trans
  exact setIntegral_mono_set (he.mono_set (Ioc_subset_Ioc_right (hr k))).norm
    (.of_forall fun _ => norm_nonneg _) (Ioc_subset_Ioc_right ht.le).eventuallySubset

end LeanGeometry.QValued
