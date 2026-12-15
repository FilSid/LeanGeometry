module

public import LeanGeometry.Ilmanen1995.VagueLocalMassBounds
import LeanGeometry.Ilmanen1995.NormalizedAreaLimit
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Positivity

/-! # Vague convergence with a moving dilation tending to the identity -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Moving spatial maps close to the identity preserve the vague limit.
The inverse relation supplies a common compact for the moving tests. -/
public theorem VagueMeasureTendsto.map_near_one
    {μ : ℕ → Measure X} {ν : Measure X} [∀ i, IsFiniteMeasureOnCompacts (μ i)]
    (hv : VagueMeasureTendsto μ atTop ν)
    (g : ℝ → X → X) (hg : Continuous (uncurry g)) (hid : ∀ x, g 1 x = x)
    (hinv : ∀ a : ℝ, 0 < a → ∀ x, g a⁻¹ (g a x) = x)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1)) :
    VagueMeasureTendsto (fun i ↦ (μ i).map (g (a i))) atTop ν := by
  intro f hf hfc
  by_cases h : ∀ x, f x = 0
  · simp [show f = fun _ ↦ 0 from funext h]
  push Not at h
  obtain ⟨x,_⟩ := h
  let J := Icc (1/2:ℝ) 2
  let K := uncurry g '' (J ×ˢ tsupport f)
  have hk : IsCompact K := (isCompact_Icc.prod hfc).image hg
  have h1 : (1:ℝ) ∈ J := by norm_num [J]
  have hsub : support f ⊆ K := fun y hy ↦ ⟨(1,y),⟨h1,subset_tsupport f hy⟩,hid y⟩
  obtain ⟨C,hC⟩ := hv.exists_uniform_compact_mass hk x
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let b (t : ℝ) (y : K) := f (g t y)
  have hb : Continuous (uncurry b) :=
    hf.comp (hg.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have hu := Continuous.tendstoUniformly b hb 1
  have hJ : ∀ᶠ i in atTop, (a i)⁻¹ ∈ J :=
    (show Tendsto (fun i ↦ (a i)⁻¹) atTop (𝓝 1) by
      simpa using ha.inv₀ one_ne_zero).eventually (Icc_mem_nhds (by norm_num) (by norm_num))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := (ε/2) / ((C:ℝ)+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hnum : δ * (C:ℝ) < ε/2 := by
    exact (mul_lt_mul_of_pos_left (lt_add_one _) hδ).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  filter_upwards [ha.eventually (Metric.tendstoUniformly_iff.mp hu δ hδ),
    ha.eventually_const_lt zero_lt_one,hJ,
    Metric.tendsto_nhds.mp (hv f hf hfc) _ (half_pos hε)] with i hi hp hj ht
  have hgi : Continuous (g (a i)) :=
    hg.comp (continuous_const.prodMk continuous_id)
  have hi' : support (f ∘ g (a i)) ⊆ K := by
    intro y hy
    exact ⟨((a i)⁻¹,g (a i) y),⟨hj,subset_tsupport f (show g (a i) y ∈ support f from hy)⟩,
      hinv _ hp y⟩
  have hu' (y : X) (hy : y ∈ K) : |f (g (a i) y) - f y| ≤ δ := by
    have h := hi ⟨y,hy⟩
    change dist (f (g 1 y)) (f (g (a i) y)) < δ at h
    rw [hid,dist_comm,Real.dist_eq] at h
    exact h.le
  have hdiff := integral_sub_abs_le_of_continuous_compact_control (hf.comp hgi) hf hk
    hi' hsub (hC i) hδ.le hu'
  rw [integral_map hgi.measurable.aemeasurable hf.aestronglyMeasurable]
  refine (dist_triangle _ (∫ x, f x ∂μ i) _).trans_lt ?_
  rw [Real.dist_eq]
  exact (add_lt_add (hdiff.trans_lt hnum) ht).trans_eq (add_halves ε)

omit [ProperSpace X] [BorelSpace X] in
/-- Multiplication of the measures by real weights tending to one. -/
public theorem VagueMeasureTendsto.smul_near_one
    {μ : ℕ → Measure X} {ν : Measure X} (hv : VagueMeasureTendsto μ atTop ν)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1)) :
    VagueMeasureTendsto (fun i ↦ ENNReal.ofReal (a i) • μ i) atTop ν := by
  intro f hf hfc
  have h := ha.mul (hv f hf hfc)
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [ha.eventually_const_lt zero_lt_one] with i hi
  rw [integral_smul_measure,ENNReal.toReal_ofReal hi.le,smul_eq_mul]

end LeanGeometry.Ilmanen1995
