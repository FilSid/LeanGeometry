module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! # The first mixed mass in Xu–Zhang Lemma 3.4

The normalized mixed fiber measures have fixed mass by the fiber
cohomology calculation. Uniform convergence of the potentials therefore
survives integration on the fibers. Given transgression tested against
a cutoff, this controls the mass of the first mixed term on the smaller
set. The result supplies the mass limit in `tendsto_eLpNorm_of_schur_mass`.
-/

public section
namespace LeanGeometry.Kahler

open Filter MeasureTheory Set
open scoped Topology ENNReal

variable {I X Y ι : Type*} [MeasurableSpace X]
  [Fintype ι] {l : Filter I} {π : X → Y} {K K' : Set Y}
  {u : I → X → ℝ} {κ : I → Y → ι → Measure X} {M : ℝ}

/-- Uniform vanishing of the transgression potential. Each normalized
mixed fiber measure is supported on its fiber, with mass at most `M`.
The measures may change with the index, including their supports within
a fiber. -/
theorem tendstoUniformlyOn_sum_integral_fiber
    (hu : TendstoUniformlyOn u 0 l (π ⁻¹' K'))
    (hκ : ∀ j y, y ∈ K' → ∀ i, κ j y i univ ≤ ENNReal.ofReal M)
    (hfiber : ∀ j y, y ∈ K' → ∀ i, ∀ᵐ x ∂κ j y i, π x = y) :
    TendstoUniformlyOn (fun j y ↦ ∑ i, ∫ x, u j x ∂κ j y i) 0 l K' := by
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  obtain ⟨δ,hδ,hlt⟩ := exists_pos_mul_lt hε
    ((Fintype.card ι : ℝ) * (ENNReal.ofReal M).toReal)
  filter_upwards [hu δ hδ] with j hj y hy
  rw [Pi.zero_apply, dist_zero_left]
  have hi (i : ι) : ‖∫ x, u j x ∂κ j y i‖ ≤ δ * (ENNReal.ofReal M).toReal := by
    have hmass := hκ j y hy i
    have : IsFiniteMeasure (κ j y i) := ⟨hmass.trans_lt ENNReal.ofReal_lt_top⟩
    refine (norm_integral_le_of_norm_le_const ?_).trans
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass) hδ.le)
    filter_upwards [hfiber j y hy i] with x hx
    have hm : x ∈ π ⁻¹' K' := by rwa [mem_preimage, hx]
    simpa only [Pi.zero_apply, dist_zero_left] using (hj x hm).le
  refine lt_of_le_of_lt ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ ↦ hi i)) ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm,
    mul_comm δ]
  exact hlt

variable [MeasurableSpace Y]

private theorem tendsto_integral_mul_of_tendstoUniformlyOn {μ : Measure Y}
    {p : I → Y → ℝ} {ψ : Y → ℝ}
    (hp : TendstoUniformlyOn p 0 l K') (hψ : Integrable ψ μ)
    (hs : ∀ y, y ∉ K' → ψ y = 0) :
    Tendsto (fun j ↦ ∫ y, p j y * ψ y ∂μ) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ,hδ,hlt⟩ := exists_pos_mul_lt hε (∫ y, ‖ψ y‖ ∂μ)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hp δ hδ] with j hj
  rw [dist_zero_right]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hψ.norm.const_mul δ) ?_) ?_
  · refine Eventually.of_forall fun y ↦ ?_
    by_cases hy : y ∈ K'
    · rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [Pi.zero_apply, dist_zero_left] using (hj y hy).le
    · simp only [hs y hy, mul_zero, norm_zero, le_refl]
  · rw [integral_const_mul, mul_comm]
    exact hlt

/-- Mass estimate on `K` from a single test of the transgression identity.
`m` is the density of the normalized first mixed term. The test uses a
nonnegative cutoff `χ` majorizing one on `K`, with its complex Laplacian
`ψ` supported in `K'`. Constants in the trace convention may be absorbed
into `ψ` and the fixed background integral `A`. -/
theorem tendsto_lintegral_of_cutoff_transgression
    {ν : Measure X} {μ : Measure Y} {m : I → X → ℝ}
    (hπ : Measurable π) (hK : MeasurableSet K)
    (hu : TendstoUniformlyOn u 0 l (π ⁻¹' K'))
    (hκ : ∀ j y, y ∈ K' → ∀ i, κ j y i univ ≤ ENNReal.ofReal M)
    (hfiber : ∀ j y, y ∈ K' → ∀ i, ∀ᵐ x ∂κ j y i, π x = y)
    {ε : I → ℝ} (hε : Tendsto ε l (𝓝 0))
    {χ ψ : Y → ℝ} (hχ : ∀ y, 0 ≤ χ y) (hχK : ∀ y ∈ K, 1 ≤ χ y)
    (hψ : Integrable ψ μ) (hs : ∀ y, y ∉ K' → ψ y = 0)
    (hint : ∀ j, Integrable (fun x ↦ χ (π x)) (ν.withDensity (fun x ↦ ENNReal.ofReal (m j x))))
    {A : ℝ} (htest : ∀ j, (∫ x, χ (π x) ∂ν.withDensity (fun x ↦ ENNReal.ofReal (m j x))) =
      ε j * A + ∫ y, (∑ i, ∫ x, u j x ∂κ j y i) * ψ y ∂μ) :
    Tendsto (fun j ↦ ∫⁻ x in π ⁻¹' K, ENNReal.ofReal (m j x) ∂ν) l (𝓝 0) := by
  have hp := tendstoUniformlyOn_sum_integral_fiber hu hκ hfiber
  have hlim := ENNReal.tendsto_ofReal
    ((hε.mul_const A).add (tendsto_integral_mul_of_tendstoUniformlyOn hp hψ hs))
  rw [zero_mul, zero_add, ENNReal.ofReal_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ bot_le) fun j ↦ ?_
  rw [← htest j, ← withDensity_apply _ (hπ hK), ← lintegral_indicator_one (hπ hK),
    ofReal_integral_eq_lintegral_ofReal (hint j) (Eventually.of_forall fun x ↦ hχ (π x))]
  apply lintegral_mono
  intro x
  by_cases hx : π x ∈ K
  · rw [indicator_of_mem (mem_preimage.mpr hx), Pi.one_apply]
    exact ENNReal.one_le_ofReal.mpr (hχK (π x) hx)
  · rw [indicator_of_notMem (mt mem_preimage.mp hx)]
    exact bot_le

end LeanGeometry.Kahler
