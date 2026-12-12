module

public import LeanGeometry.GMT.QValued.DLSIntrinsicNet
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Intrinsic Poincaré inequality from scalar distance tests

Cover a ball around an optimal center at scale comparable with the Lᵖ
radius. Points outside it are charged to a quarter of the radius, while
inside we use one of the finitely many small-ball probes. No vector
embedding or retraction is involved.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {n Q : ℕ} {M Y : Type*} [MeasurableSpace M] [MetricSpace Y]
  {μ : Measure M} [IsFiniteMeasure μ] {p : ℝ≥0∞} {f : M → Y}
local notation "Z" => Sym (Source n) Q
local notation "W" => (μ.real univ ^ p.toReal⁻¹)

variable {N : ℕ} {E : ℝ}

private theorem lp_estimate (hp : 1 ≤ p) (hμ : μ ≠ 0) {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    {u : M → ℝ} {e : Fin N → M → ℝ} (hu : MemLp u p μ)
    (he : ∀ i, MemLp (e i) p μ) (he' : ∀ i, lpNorm (e i) p μ ≤ E)
    (h : ∀ x, r ≤ a + 1/4 * u x + ∑ i, |e i x|) :
    r * W ≤ a * W + 1/4 * lpNorm u p μ + (N:ℝ) * E := by
  have hp' := (zero_lt_one.trans_le hp).ne'
  have h₁ := memLp_const (μ:=μ) (p:=p) a
  have h₂ : MemLp ((1/4:ℝ) • u) p μ := hu.const_mul _
  have h₃ (i : Fin N) (_ : i ∈ Finset.univ) : MemLp |e i| p μ := (he i).norm
  have hl : lpNorm (fun _ : M => r) p μ ≤
      lpNorm (fun _ : M => a) p μ + lpNorm ((1/4:ℝ) • u) p μ + ∑ i, lpNorm |e i| p μ := by
    refine (lpNorm_mono_real ((h₁.add h₂).add (memLp_finsetSum' _ h₃)) ?_).trans
      ((lpNorm_add_le (h₁.add h₂) hp).trans (add_le_add (lpNorm_add_le h₁ hp) (lpNorm_sum_le h₃ hp)))
    intro x
    simpa only [Real.norm_of_nonneg hr,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Finset.sum_apply,Pi.abs_apply] using h x
  rw [lpNorm_const hp' hμ,lpNorm_const hp' hμ,Real.norm_of_nonneg hr,
    Real.norm_of_nonneg ha,lpNorm_const_smul,coe_nnNorm,Real.norm_of_nonneg (by norm_num :
      (0:ℝ) ≤ 1/4)] at hl
  refine hl.trans (add_le_add_right ?_ _)
  have hs : (∑ i, lpNorm |e i| p μ) ≤ ∑ _ : Fin N, E := by
    apply Finset.sum_le_sum
    intro i _
    rw [lpNorm_abs (he i).aestronglyMeasurable]
    exact he' i
  simpa using hs

set_option maxHeartbeats 450000 in
/-- Any uniform Lᵖ Poincaré inequality for the distance probes implies the
metric one. The constant depends only on the dimensions of the tuples. -/
theorem dls_intrinsic_poincare_of_probes (n Q : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {M : Type*} [MeasurableSpace M] (μ : Measure M) [IsFiniteMeasure μ]
      (p : ℝ≥0∞), 1 ≤ p → ∀ f : M → Sym (Source n) Q,
      (∀ T, MemLp (fun x => dist (f x) T) p μ) → ∀ E : ℝ, 0 ≤ E →
      (∀ T, ∃ c : ℝ, lpNorm (fun x => dist (f x) T - c) p μ ≤ E) →
      ∃ T, lpNorm (fun x => dist (f x) T) p μ ≤ K * E := by
  obtain ⟨N,hnet⟩ := dls_matching_net n Q
  refine ⟨2 * ((N:ℝ) + 1),by positivity,?_⟩
  intro M _ μ _ p hp f hf E hE h
  let Z' := Sym (Source n) Q
  let : Nonempty Z' := ⟨Sym.replicate Q 0⟩
  let : ProperSpace Z' := matching_properSpace
  by_cases hμ : μ = 0
  · refine ⟨Sym.replicate Q 0,?_⟩
    simp [hμ,lpNorm]
    positivity
  obtain ⟨T,hT⟩ := dls_least_lp_radius hp hμ hf
  let w := μ.real univ ^ p.toReal⁻¹
  have hw : 0 < w := Real.rpow_pos_of_pos
    (ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hμ).ne' (measure_ne_top _ _)) _
  let u (x : M) := dist (f x) T
  let r := lpNorm u p μ / w
  have hr : 0 ≤ r := div_nonneg lpNorm_nonneg hw.le
  have heq : r*w = lpNorm u p μ := div_mul_cancel₀ _ hw.ne'
  refine ⟨T,?_⟩
  change lpNorm u p μ ≤ _
  rcases hr.eq_or_lt with h₀|h₀
  · rw [← heq,← h₀,zero_mul]; positivity
  obtain ⟨v,hv⟩ := hnet T r h₀
  choose c hc using fun i => h (v i)
  let e (i : Fin N) (x : M) := dist (f x) (v i) - c i
  have he (i : Fin N) : MemLp (e i) p μ := (hf _).sub (memLp_const _)
  have hmin (i : Fin N) : r ≤ |c i| + E / w := by
    have h₁ := (hT (v i)).trans (lpNorm_le_lpNorm_add_lpNorm_sub' (memLp_const (c i)) hp)
    rw [lpNorm_const (zero_lt_one.trans_le hp).ne' hμ,Real.norm_eq_abs] at h₁
    rw [← sub_le_iff_le_add',le_div_iff₀ hw,sub_mul,heq]
    exact sub_le_iff_le_add'.mpr (h₁.trans (add_le_add_right (hc i) _))
  have hpt (x : M) : r ≤ (E/w + r/4) + 1/4 * u x + ∑ i, |e i x| := by
    have hsum : 0 ≤ ∑ i, |e i x| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    rcases le_total (4*r) (u x) with hfar|hnear
    · linarith only [hfar,hsum,hr,div_nonneg hE hw.le]
    obtain ⟨i,hi⟩ := hv _ hnear
    have hi' := Finset.single_le_sum (f:=fun j => |e j x|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have hh : |c i| ≤ dist (f x) (v i) + |e i x| := by
      have h := abs_sub (dist (f x) (v i)) (e i x)
      rwa [abs_of_nonneg dist_nonneg,show dist (f x) (v i) - e i x = c i by
        unfold e; ring] at h
    linarith only [hi,hi',hh,hmin i,show 0 ≤ u x from dist_nonneg]
  have hbound := lp_estimate hp hμ hr (by positivity : 0 ≤ E/w + r/4) (hf T) he hc hpt
  change r*w ≤ (E/w + r/4)*w + 1/4 * lpNorm u p μ + (N:ℝ)*E at hbound
  rw [add_mul,div_mul_cancel₀ E hw.ne'] at hbound
  linarith only [hbound,heq]

end LeanGeometry.QValued
