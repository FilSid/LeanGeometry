module

public import LeanGeometry.GMT.QValued.DLSErrataWeakLimit
public import LeanGeometry.GMT.QValued.WeakPartial
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # Weak closure of a distance probe with a common derivative bound

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
Theorem 0.8, compactness step corrected in §1 of the authors' errata.
A scalar probe may use its own weakly convergent derivative subsequence.
The limiting majorant is prescribed before that subsequence is chosen.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

/-- Weak sequential compactness for bounded sequences in a real separable
Hilbert space, by Riesz representation and sequential Banach–Alaoglu. -/
theorem dls_weak_subseq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {F : ℕ → H}
    (hbound : ∃ C : ℝ, ∀ n, ‖F n‖ ≤ C) :
    ∃ (σ : ℕ → ℕ) (f : H), StrictMono σ ∧
      Tendsto (fun n => toWeakSpace ℝ _ (F (σ n))) atTop (𝓝 (toWeakSpace ℝ _ f)) := by
  obtain ⟨C,hC⟩ := hbound
  let R := InnerProductSpace.toDual ℝ H
  let D (n : ℕ) : WeakDual ℝ H := StrongDual.toWeakDual (R (F n))
  have hD (n : ℕ) : D n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) C := by
    change dist (R (F n)) 0 ≤ C
    rw [dist_zero_right, R.norm_map]
    exact hC n
  obtain ⟨d,_,σ,hσ,hd⟩ := WeakDual.isSeqCompact_closedBall ℝ H 0 C hD
  obtain ⟨f,hf⟩ := R.surjective (WeakDual.toStrongDual d)
  refine ⟨σ,f,hσ,?_⟩
  have hinj : Function.Injective (topDualPairing ℝ H).flip :=
    separatingDual_iff_injective.mp (inferInstance : SeparatingDual ℝ H)
  apply (WeakBilin.tendsto_iff_forall_eval_tendsto _ hinj).mpr
  intro L
  obtain ⟨y,rfl⟩ := R.surjective L
  change Tendsto (fun n => ⟪y, F (σ n)⟫) atTop (𝓝 ⟪y, f⟫)
  simp_rw [real_inner_comm _ y]
  change Tendsto (fun n => D (σ n) y) atTop (𝓝 (R f y))
  rw [hf]
  exact ((WeakDual.eval_continuous y).tendsto d).comp hd

/-- In particular, the L² sequence need not have pointwise convergent
representatives. Countable generation and σ-finiteness imply separability. -/
theorem dls_l2_weak_subseq {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] {μ : Measure X} [SFinite μ]
    {F : ℕ → Lp ℝ 2 μ} (hbound : ∃ C : ℝ, ∀ n, ‖F n‖ ≤ C) :
    ∃ (σ : ℕ → ℕ) (f : Lp ℝ 2 μ), StrictMono σ ∧
      Tendsto (fun n => toWeakSpace ℝ _ (F (σ n))) atTop (𝓝 (toWeakSpace ℝ _ f)) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  exact dls_weak_subseq hbound

private theorem test_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ : X → ℝ} (hφ : MemLp φ 2 μ) (G : Lp ℝ 2 μ) :
    InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) (hφ.toLp φ) G = ∫ x, G x * φ x ∂μ := by
  rw [InnerProductSpace.toDual_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hφ.coeFn_toLp] with x hx
  rw [hx, Real.inner_apply, mul_comm]

/-- Weak L² convergence may be tested against any square-integrable scalar. -/
theorem dls_weak_integral_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℕ → Lp ℝ 2 μ} {f : Lp ℝ 2 μ}
    (hw : Tendsto (fun n => toWeakSpace ℝ _ (F n)) atTop (𝓝 (toWeakSpace ℝ _ f)))
    {φ : X → ℝ} (hφ : MemLp φ 2 μ) :
    Tendsto (fun n => ∫ x, F n x * φ x ∂μ) atTop (𝓝 (∫ x, f x * φ x ∂μ)) := by
  let L := InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) (hφ.toLp φ)
  simp_rw [← test_integral hφ]
  exact ((WeakBilin.eval_continuous (topDualPairing ℝ (Lp ℝ 2 μ)).flip L).tendsto _).comp hw

private theorem integral_toLp_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} (hg : MemLp g 2 μ) (φ : X → ℝ) :
    (∫ x, hg.toLp g x * φ x ∂μ) = ∫ x, g x * φ x ∂μ := by
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

private theorem memLp_on_bounded_open {m : ℕ} {Ω : Set (Source m)}
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) {φ : Source m → ℝ} (hφ : Continuous φ) :
    MemLp φ 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hbd.measure_lt_top.ne
  obtain ⟨C,hC⟩ := hbd.isCompact_closure.bddAbove_image hφ.norm.continuousOn
  apply MemLp.of_bound hφ.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  exact hC (mem_image_of_mem _ (subset_closure hx))

/-- The corrected compactness step of DLS Theorem 0.8, for one probe and
one coordinate direction. A strongly L²-converging sequence of probes whose
weak partials are dominated by B inherits the weak L² limit b as a bound.
The result does not assume an a.e. convergent sequence of derivatives. -/
theorem dls_weak_probe_closed {m : ℕ} {Ω : Set (Source m)}
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) {j : Fin m}
    {u : ℕ → Source m → ℝ} {v : Source m → ℝ}
    {B : ℕ → Lp ℝ 2 (volume.restrict Ω)} {b : Lp ℝ 2 (volume.restrict Ω)}
    (hu : ∀ n, MemLp (u n) 2 (volume.restrict Ω))
    (hv : MemLp v 2 (volume.restrict Ω))
    (hlim : Tendsto (fun k => eLpNorm (fun x => u k x - v x) 2 (volume.restrict Ω))
      atTop (𝓝 0))
    (hw : Tendsto (fun k => toWeakSpace ℝ _ (B k)) atTop (𝓝 (toWeakSpace ℝ _ b)))
    (hbound : ∃ C : ℝ, ∀ n, ‖B n‖ ≤ C)
    (hd : ∀ n, ∃ g : Source m → ℝ, MemLp g 2 (volume.restrict Ω) ∧
      IsWeakPartial Ω (u n) g j ∧ ∀ᵐ x ∂volume.restrict Ω, |g x| ≤ B n x) :
    ∃ g : Source m → ℝ, MemLp g 2 (volume.restrict Ω) ∧
      IsWeakPartial Ω v g j ∧ ∀ᵐ x ∂volume.restrict Ω, |g x| ≤ b x := by
  choose g hg hdg hgb using hd
  let μ := volume.restrict Ω
  let G (n : ℕ) : Lp ℝ 2 μ := (hg n).toLp (g n)
  have hG (n : ℕ) : ∀ᵐ x ∂μ, |G n x| ≤ B n x := by
    filter_upwards [(hg n).coeFn_toLp, hgb n] with x hx h
    exact (congrArg abs hx).trans_le h
  obtain ⟨C,hC⟩ := hbound
  have hnorm (n : ℕ) : ‖G n‖ ≤ C := by
    apply le_trans _ (hC n)
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hG n] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact hx.trans (le_abs_self _)
  obtain ⟨σ,z,hσ,hz⟩ := dls_l2_weak_subseq ⟨C,hnorm⟩
  have hw' : Tendsto (fun n => toWeakSpace ℝ _ (B (σ n))) atTop (𝓝 (toWeakSpace ℝ _ b)) :=
    hw.comp hσ.tendsto_atTop
  refine ⟨z, Lp.memLp z, ?_, dls_errata_weak_limit_bound hz hw' (fun n => hG (σ n))⟩
  intro φ hφ hs hsub
  let ψ := fun x => fderiv ℝ φ x (EuclideanSpace.single j 1)
  have hφ₂ := memLp_on_bounded_open hΩ hbd hφ.continuous
  have hψ₂ : MemLp ψ 2 μ := memLp_on_bounded_open hΩ hbd
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hstrong := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu v hv).mpr hlim
  have hweak : Tendsto (fun n => toWeakSpace ℝ _ ((hu n).toLp (u n)))
      atTop (𝓝 (toWeakSpace ℝ _ (hv.toLp v))) :=
    ((toWeakSpaceCLM ℝ (Lp ℝ 2 μ)).continuous.tendsto _).comp hstrong
  have hleft := dls_weak_integral_mul hz hφ₂
  have hright := ((dls_weak_integral_mul hweak hψ₂).comp hσ.tendsto_atTop).neg
  rw [integral_toLp_mul hv ψ] at hright
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  apply Eventually.of_forall
  intro n
  change -(∫ x in Ω, (hu (σ n)).toLp (u (σ n)) x * ψ x) =
    ∫ x in Ω, (hg (σ n)).toLp (g (σ n)) x * φ x
  rw [integral_toLp_mul (hu (σ n)), integral_toLp_mul (hg (σ n))]
  exact (hdg (σ n) φ hφ hs hsub).symm

end LeanGeometry.QValued
