module

public import LeanGeometry.GMT.QValued.DLSWeakProbe
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Passing a common weak derivative bound to the limit

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
Proposition 4.2 and formula (0.2). For a common derivative bound b,
divide the derivatives by √b on the positive set. The quotients are
bounded in L² by √b, and multiplication by √b recovers the original
functions. This yields weak compactness against bounded tests even
when the original exponent is 1 or ∞.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

private theorem sqrt_factor {x b : ℝ} (hx : |x| ≤ b) :
    |x / Real.sqrt b| ≤ Real.sqrt b ∧ x / Real.sqrt b * Real.sqrt b = x := by
  have hb := (abs_nonneg x).trans hx
  rcases hb.eq_or_lt with h|h
  · subst b
    have := abs_nonpos_iff.mp hx
    simp [this]
  · have hp := Real.sqrt_pos.mpr h
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,Real.mul_self_sqrt hb,div_mul_cancel₀ _ hp.ne']
    exact ⟨hx,rfl⟩

/-- A sequence dominated by one Lᵖ function, 1 ≤ p ≤ ∞, has a subsequence
converging against all bounded measurable functions. The same pointwise
bound holds for the limit. -/
theorem dls_dominated_subseq {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] {μ : Measure X} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {b : X → ℝ} (hb : MemLp b p μ) {g : ℕ → X → ℝ}
    (hg : ∀ n, MemLp (g n) p μ) (hgb : ∀ n, ∀ᵐ x ∂μ, |g n x| ≤ b x) :
    ∃ (σ : ℕ → ℕ) (z : X → ℝ), StrictMono σ ∧ MemLp z p μ ∧
      (∀ᵐ x ∂μ, |z x| ≤ b x) ∧ ∀ φ : X → ℝ, MemLp φ ∞ μ →
        Tendsto (fun k => ∫ x, g (σ k) x * φ x ∂μ) atTop (𝓝 (∫ x, z x * φ x ∂μ)) := by
  let w (x : X) := Real.sqrt (b x)
  have hn : ∀ᵐ x ∂μ, 0 ≤ b x := by
    filter_upwards [hgb 0] with x hx using (abs_nonneg _).trans hx
  have hw : MemLp w 2 μ := by
    apply (memLp_two_iff_integrable_sq hb.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable).mpr
    exact (hb.integrable hp).congr (hn.mono fun _ hx => (Real.sq_sqrt hx).symm)
  have hq (n : ℕ) : MemLp (g n / w) 2 μ := by
    apply hw.mono' ((hg n).aestronglyMeasurable.aemeasurable.div
      hw.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    filter_upwards [hgb n] with x hx
    rw [Real.norm_eq_abs]
    exact (sqrt_factor hx).1
  let W := hw.toLp w
  let G (n : ℕ) := (hq n).toLp (g n / w)
  have hG (n : ℕ) : ∀ᵐ x ∂μ, |G n x| ≤ W x := by
    filter_upwards [(hq n).coeFn_toLp, hw.coeFn_toLp, hgb n] with x hx hwx hbx
    exact (congrArg abs hx).trans_le ((sqrt_factor hbx).1.trans_eq hwx.symm)
  have hnorm (n : ℕ) : ‖G n‖ ≤ ‖W‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hG n] with x hx
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    exact hx.trans (le_abs_self _)
  obtain ⟨σ,h,hσ,hlim⟩ := dls_l2_weak_subseq ⟨‖W‖,hnorm⟩
  have hhw : ∀ᵐ x ∂μ, |h x| ≤ W x :=
    dls_errata_weak_limit_bound (G := fun _ => W) hlim tendsto_const_nhds (fun n => hG (σ n))
  let z (x : X) := h x * w x
  have hz : ∀ᵐ x ∂μ, |z x| ≤ b x := by
    filter_upwards [hhw,hw.coeFn_toLp,hn] with x hx hwx hbx
    have hw0 : 0 ≤ w x := Real.sqrt_nonneg _
    rw [show z x = h x * w x from rfl,abs_mul,abs_of_nonneg hw0]
    exact (mul_le_mul_of_nonneg_right (hx.trans_eq hwx) hw0).trans_eq (Real.mul_self_sqrt hbx)
  refine ⟨σ,z,hσ,hb.mono' ((Lp.memLp h).aestronglyMeasurable.mul
    hw.aestronglyMeasurable) ?_,hz,?_⟩
  · simpa only [Real.norm_eq_abs] using hz
  intro φ hφ
  have ht := dls_weak_integral_mul hlim (show MemLp (fun x => w x * φ x) 2 μ from hw.fun_mul hφ)
  simp only [← mul_assoc] at ht
  apply ht.congr'
  filter_upwards with k
  apply integral_congr_ae
  filter_upwards [(hq (σ k)).coeFn_toLp,hgb (σ k)] with x hx hbx
  exact congrArg (· * φ x) ((congrArg (· * w x) hx).trans (sqrt_factor hbx).2)

/-- A common Lᵖ bound for the j-th derivatives persists under convergence
of the scalar functions tested against partial derivatives of test functions. -/
theorem dls_dominated_weak_partial {m : ℕ} {Ω : Set (Source m)}
    (hbd : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) {j : Fin m} {b : Source m → ℝ}
    (hb : MemLp b p (volume.restrict Ω)) {u : ℕ → Source m → ℝ} {v : Source m → ℝ}
    (hd : ∀ n, ∃ g : Source m → ℝ, MemLp g p (volume.restrict Ω) ∧
      IsWeakPartial Ω (u n) g j ∧ ∀ᵐ x ∂volume.restrict Ω, |g x| ≤ b x)
    (hlim : ∀ φ : Source m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      Tendsto (fun n => ∫ x in Ω, u n x * fderiv ℝ φ x (EuclideanSpace.single j 1))
        atTop (𝓝 (∫ x in Ω, v x * fderiv ℝ φ x (EuclideanSpace.single j 1)))) :
    ∃ g : Source m → ℝ, MemLp g p (volume.restrict Ω) ∧
      IsWeakPartial Ω v g j ∧ ∀ᵐ x ∂volume.restrict Ω, |g x| ≤ b x := by
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hbd.measure_lt_top.ne
  choose g hg hg' hgb using hd
  obtain ⟨σ,z,hσ,hz,hzb,ht⟩ := dls_dominated_subseq hp hb hg hgb
  refine ⟨z,hz,?_,hzb⟩
  intro φ hφ hc hs
  apply tendsto_nhds_unique (ht φ (hφ.continuous.memLp_top_of_hasCompactSupport hc _))
  exact ((hlim φ hφ hc hs).neg.comp hσ.tendsto_atTop).congr'
    (Eventually.of_forall fun k => (hg' (σ k) φ hφ hc hs).symm)

/-- Pointwise convergence with an L¹ envelope suffices to pass a common
Lᵖ derivative estimate to the limit for all 1 ≤ p ≤ ∞. -/
theorem dls_dominated_weak_partial_of_bound {m : ℕ} {Ω : Set (Source m)}
    (hbd : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) {j : Fin m} {b : Source m → ℝ}
    (hb : MemLp b p (volume.restrict Ω)) {u : ℕ → Source m → ℝ} {v : Source m → ℝ}
    (hd : ∀ n, ∃ g : Source m → ℝ, MemLp g p (volume.restrict Ω) ∧
      IsWeakPartial Ω (u n) g j ∧ ∀ᵐ x ∂volume.restrict Ω, |g x| ≤ b x)
    (hu : ∀ n, MemLp (u n) p (volume.restrict Ω)) {C : Source m → ℝ} (hC : IntegrableOn C Ω)
    (hbound : ∀ n, ∀ᵐ x ∂volume.restrict Ω, |u n x| ≤ C x)
    (hlim : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    ∃ g : Source m → ℝ, MemLp g p (volume.restrict Ω) ∧
      IsWeakPartial Ω v g j ∧ ∀ᵐ x ∂volume.restrict Ω, |g x| ≤ b x := by
  apply dls_dominated_weak_partial hbd hp hb hd
  intro φ hφ hc _
  let ψ := fun x => fderiv ℝ φ x (EuclideanSpace.single j 1)
  have hψ : Continuous ψ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hk : HasCompactSupport ψ := (hc.fderiv ℝ).comp_left
    (g := fun L : Source m →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) rfl
  apply tendsto_integral_of_dominated_convergence (C * |ψ|)
  · exact fun n => (hu n).aestronglyMeasurable.mul hψ.aestronglyMeasurable
  · exact (show Integrable C (volume.restrict Ω) from hC).mul_of_top_left
      (hψ.memLp_top_of_hasCompactSupport hk _).abs
  · intro n
    filter_upwards [hbound n] with x hx
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  · filter_upwards [hlim] with x hx
    exact hx.mul_const (ψ x)

end LeanGeometry.QValued
