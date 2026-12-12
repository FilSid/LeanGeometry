module

public import LeanGeometry.GMT.QValued.DLSEmbedScalar
import LeanGeometry.GMT.QValued.DLSTraceRellich
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Scalar Rellich compactness at all strictly subcritical exponents

Compactness in Lᵖ gives convergence in measure. A uniform estimate at a
slightly larger exponent gives uniform integrability in Lᵠ. Together
these give strong subsequential convergence by Vitali's theorem.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TauCeti TopologicalSpace
open scoped NNReal ENNReal Topology

private theorem subcritical_uniform_integrability {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [IsFiniteMeasure μ] {q r : ℝ≥0} (hq : 1 ≤ q) (hr : q < r)
    {u : ℕ → Y → ℝ} (hu : ∀ k, MemLp (u k) r μ) {C : ℝ}
    (hC : ∀ k, (eLpNorm (u k) r μ).toReal ≤ C) :
    UniformIntegrable u q μ := by
  let d := 1/(q : ℝ≥0∞).toReal - 1/(r : ℝ≥0∞).toReal
  have hd : 0 < d := by
    simp only [d, ENNReal.coe_toReal]
    exact sub_pos.mpr (one_div_lt_one_div_of_lt (by exact_mod_cast zero_lt_one.trans_le hq)
      (by exact_mod_cast hr))
  have he (i : ℕ) : eLpNorm (u i) r μ ≤ ENNReal.ofReal C :=
    (ENNReal.ofReal_toReal (hu i).eLpNorm_ne_top).symm.le.trans (ENNReal.ofReal_le_ofReal (hC i))
  have hle (i : ℕ) (s : Set Y) :
      eLpNorm (u i) q (μ.restrict s) ≤ ENNReal.ofReal C * μ s ^ d := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (ENNReal.coe_le_coe.mpr hr.le) ((hu i).restrict s).aestronglyMeasurable
    rw [Measure.restrict_apply_univ] at h
    exact h.trans (mul_le_mul_left ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (he i)) _)
  constructor
  · apply unifIntegrable_iff.mpr
    intro ε hε
    have ht : Tendsto (fun a : ℝ≥0∞ => ENNReal.ofReal C * a^d) (𝓝 0) (𝓝 0) := by
      have ht := ENNReal.Tendsto.const_mul
        ((ENNReal.continuous_rpow_const (y := d)).tendsto 0) (.inr (ENNReal.ofReal_ne_top (r := C)))
      simpa [ENNReal.zero_rpow_of_pos hd] using ht
    obtain ⟨δ,hδ,h⟩ := ENNReal.nhds_zero_basis_Iic.eventually_iff.mp
      (ENNReal.tendsto_nhds_zero.mp ht ε hε)
    exact ⟨δ,hδ,fun i s hs => (hle i s).trans (h hs)⟩
  · have hfin : ENNReal.ofReal C * μ univ ^ d ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hd.le (measure_ne_top _ _))
    refine ⟨(ENNReal.ofReal C * μ univ ^ d).toNNReal,fun i => ?_⟩
    rw [ENNReal.coe_toNNReal hfin]
    simpa only [Measure.restrict_univ] using hle i univ

variable {n : ℕ} {Ω : Opens (Source (n+1))} {p q : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
local notation "X" => Source (n+1)

/-- Strong subsequential compactness in Lᵠ on a bounded chart domain.
The strict exponent inequality includes every finite q when p = n + 1. -/
theorem dls_scalar_rellich (hb : Bornology.IsBounded (Ω : Set X))
    (h : HasDLSBoundaryCharts Ω) (hp : p ≤ ↑(n+1 : ℕ)) (hq : 1 ≤ q)
    (hsub : (p : ℝ)⁻¹ - ((n+1 : ℕ) : ℝ)⁻¹ < (q : ℝ)⁻¹)
    (w : ℕ → W1p volume Ω p) {M : ℝ} (hw : ∀ k, ‖w k‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (v : X → ℝ), StrictMono φ ∧ MemLp v q (volume.restrict (Ω : Set X)) ∧
      Tendsto (fun k => eLpNorm ((W1p.value (w (φ k)) : X → ℝ) - v) q
        (volume.restrict (Ω : Set X))) atTop (𝓝 0) := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set X)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast zero_lt_one.trans_le hq
  have hc : ContinuousAt (fun r : ℝ => r⁻¹) (q : ℝ) :=
    continuousAt_id.inv₀ hq0.ne'
  have hr : ∀ᶠ r in 𝓝[>] (q : ℝ), (q : ℝ) < r ∧ (p : ℝ)⁻¹ - ((n+1 : ℕ) : ℝ)⁻¹ < r⁻¹ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (hc.preimage_mem_nhds (lt_mem_nhds hsub))] with _ a b using ⟨a,b⟩
  obtain ⟨r,hr,hsub'⟩ := hr.exists
  let r' : ℝ≥0 := ⟨r,(hq0.trans hr).le⟩
  have hr' : q < r' := hr
  obtain ⟨C,hC,hbound⟩ := dls_scalar_embedding hb h hp (hq.trans hr'.le) hsub'.le
  have hK := (dls_isCompactOperator_valueL_all (p := p) ENNReal.coe_ne_top hb h)
    |>.isCompact_closure_image_closedBall M
  obtain ⟨v,_,φ,hφ,hv⟩ := hK.tendsto_subseq (x := fun k => W1p.valueL (w k))
    (fun k => subset_closure ⟨w k,mem_closedBall_zero_iff.mpr (hw k),rfl⟩)
  simp only [Function.comp_def,W1p.valueL_apply] at hv
  have hm := tendstoInMeasure_of_tendsto_Lp hv
  have hu := subcritical_uniform_integrability (u := fun k => (W1p.value (w (φ k)) : X → ℝ))
    hq hr' (fun k => (hbound _).1) (C := C*M)
    (fun k => (hbound _).2.trans (mul_le_mul_of_nonneg_left (hw _) hC))
  have hv' := hu.memLp_of_tendstoInMeasure hm
  exact ⟨φ,v,hφ,hv',tendsto_Lp_finite_of_tendstoInMeasure (by exact_mod_cast hq)
    ENNReal.coe_ne_top hu.aestronglyMeasurable hv' hu.1 hm⟩

end LeanGeometry.QValued
