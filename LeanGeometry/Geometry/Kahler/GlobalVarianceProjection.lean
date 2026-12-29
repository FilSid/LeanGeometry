module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! # Projection onto a weak kernel

The annihilator of any collection of L² tests has a unique closest
element. If this element is constant, the centered observable pairs
to zero against every member of the annihilator.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory Set Submodule
open scoped ComplexConjugate InnerProductSpace

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem weak_inner {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ x, conj (f x) * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy, RCLike.inner_apply, mul_comm]

private theorem weak_dist_sq {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖hf.toLp f - hg.toLp g‖ ^ 2 = ∫ x, ‖f x - g x‖ ^ 2 ∂μ := by
  rw [← MemLp.toLp_sub]
  apply Complex.ofReal_injective
  have h : ⟪(hf.sub hg).toLp (f - g), (hf.sub hg).toLp (f - g)⟫_ℂ =
      (‖(hf.sub hg).toLp (f - g)‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
  rw [Complex.ofReal_pow, ← h, weak_inner, ← integral_complex_ofReal]
  simp only [Pi.sub_apply, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

private theorem orthogonal_tests {F : ι → X → ℂ} (hF : ∀ i, MemLp (F i) 2 μ)
    {g : X → ℂ} (hg : MemLp g 2 μ) :
    hg.toLp g ∈ (span ℂ (range fun i ↦ (hF i).toLp (F i)))ᗮ ↔
      ∀ i, (∫ x, conj (g x) * F i x ∂μ) = 0 := by
  constructor
  · intro h i
    rw [← weak_inner hg (hF i)]
    exact inner_left_of_mem_orthogonal (subset_span (mem_range_self i)) h
  intro h
  have hs : span ℂ (range fun i ↦ (hF i).toLp (F i)) ≤ (ℂ ∙ hg.toLp g)ᗮ := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply mem_orthogonal_singleton_iff_inner_right.mpr
    rw [weak_inner]
    exact h i
  exact (mem_orthogonal' _ _).mpr fun _ hy ↦ mem_orthogonal_singleton_iff_inner_right.mp (hs hy)

private theorem eq_of_projection_bound {K : Submodule ℂ (Lp ℂ 2 μ)}
    {x y z : Lp ℂ 2 μ} (hy : y ∈ K) (hz : z ∈ K) (ho : x - y ∈ Kᗮ)
    (h : ‖z - x‖ ^ 2 ≤ ‖y - x‖ ^ 2) : z = y := by
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (y - z) (x - y)
    (inner_right_of_mem_orthogonal (K.sub_mem hy hz) ho)
  rw [show y - z + (x - y) = x - z by abel] at he
  rw [norm_sub_rev z, norm_sub_rev y] at h
  by_contra hn
  have hp := sq_pos_of_pos (norm_sub_pos_iff.mpr (Ne.symm hn))
  linarith only [he, h, hp]

/-- The criterion for identifying the holomorphic projection with the mean.
The hypothesis about closest elements only concerns this particular observable. -/
theorem integral_centered_eq_zero_of_nearest_constant [IsFiniteMeasure μ]
    (F : ι → X → ℂ) (hF : ∀ i, MemLp (F i) 2 μ)
    (h₀ : ∀ i, (∫ x, F i x ∂μ) = 0)
    {S : X → ℂ} (hS : MemLp S 2 μ)
    (hc : ∀ p : X → ℂ, MemLp p 2 μ → (∀ i, (∫ x, conj (p x) * F i x ∂μ) = 0) →
      (∀ q : X → ℂ, MemLp q 2 μ → (∀ i, (∫ x, conj (q x) * F i x ∂μ) = 0) →
        (∫ x, ‖q x - S x‖ ^ 2 ∂μ) ≤ (∫ x, ‖p x - S x‖ ^ 2 ∂μ) → q =ᵐ[μ] p) →
      ∃ c : ℂ, ∀ᵐ x ∂μ, p x = c)
    (u : X → ℂ) (hu : MemLp u 2 μ) (ht : ∀ i, (∫ x, conj (u x) * F i x ∂μ) = 0) :
    (∫ x, conj (u x) * (S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)) ∂μ) = 0 := by
  by_cases hμ : μ = 0
  · simp [hμ]
  let : NeZero μ := ⟨hμ⟩
  let K := (span ℂ (range fun i ↦ (hF i).toLp (F i)))ᗮ
  let p := K.starProjection (hS.toLp S)
  have hp : p ∈ K := K.starProjection_apply_mem _
  have ho : hS.toLp S - p ∈ Kᗮ := K.sub_starProjection_mem_orthogonal _
  have he : (Lp.memLp p).toLp p = p := Lp.toLp_coeFn p _
  have hn : ∀ i, (∫ x, conj (p x) * F i x ∂μ) = 0 :=
    (orthogonal_tests hF (Lp.memLp p)).mp (he.symm ▸ hp)
  obtain ⟨c, hcp⟩ := hc p (Lp.memLp p) hn (by
    intro q hq hq₀ hq'
    rw [← weak_dist_sq hq hS, ← weak_dist_sq (Lp.memLp p) hS, he] at hq'
    have h := eq_of_projection_bound hp ((orthogonal_tests hF hq).mpr hq₀) ho hq'
    exact hq.coeFn_toLp.symm.trans (Filter.EventuallyEq.of_eq (congrArg (fun v : Lp ℂ 2 μ ↦
      (v : X → ℂ)) h)))
  have horth (v : X → ℂ) (hv : MemLp v 2 μ)
      (hv₀ : ∀ i, (∫ x, conj (v x) * F i x ∂μ) = 0) :
      (∫ x, conj (v x) * (S x - c) ∂μ) = 0 := by
    have h := inner_right_of_mem_orthogonal ((orthogonal_tests hF hv).mpr hv₀) ho
    rw [← he, ← MemLp.toLp_sub, weak_inner] at h
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards [hcp] with x hx
    rw [Pi.sub_apply, hx]
  have hm := horth (fun _ ↦ 1) (memLp_const _) fun i ↦ by simpa only [map_one, one_mul] using h₀ i
  simp only [map_one, one_mul] at hm
  rw [integral_sub (hS.integrable (by norm_num)) (integrable_const _),
    integral_const, Complex.real_smul, sub_eq_zero] at hm
  rw [hm, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr measureReal_univ_ne_zero)]
  exact horth u hu ht

end LeanGeometry.Kahler
