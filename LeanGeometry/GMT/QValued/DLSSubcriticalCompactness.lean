module

public import LeanGeometry.GMT.QValued.DLSIntervalSobolev
import LeanGeometry.GMT.QValued.HirschRetraction
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Compactness below the critical Hölder exponent

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
Proposition 2.11(iii) and Remark 4.7, scalar case on [0,1] at p = 2.
The endpoint exponent 1/2 gives equicontinuity. Compact convergence in
the Hölder norm is asserted only for 0 < β < 1/2.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal

variable {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {K M : ℝ}

/-- Uniform convergence and a common half-Hölder estimate imply convergence
of the error in each strictly smaller Hölder seminorm. -/
theorem dls_subcritical_interpolation {s : Set ℝ} (hK : 0 ≤ K)
    (hh : ∀ n, ∀ x ∈ s, ∀ y ∈ s, |f n x - f n y| ≤ K * |x-y|^((1:ℝ)/2))
    (hlim : TendstoUniformlyOn f g atTop s) {β : ℝ} (hβ : 0 < β) (hlt : β < 1/2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ s, ∀ y ∈ s,
      |(f n x - g x) - (f n y - g y)| ≤ ε * |x-y|^β := by
  have hg (x) (hx : x ∈ s) (y) (hy : y ∈ s) :
      |g x - g y| ≤ K * |x-y|^((1:ℝ)/2) :=
    le_of_tendsto (((hlim.tendsto_at hx).sub (hlim.tendsto_at hy)).abs)
      (Eventually.of_forall fun n => hh n x hx y hy)
  have hgap : 0 < 1/2 - β := sub_pos.mpr hlt
  have hmod : Tendsto (fun d : ℝ => 2*K*d^(1/2 - β)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun d : ℝ => 2*K*d^(1/2 - β)) :=
      continuous_const.mul (Real.continuous_rpow_const hgap.le)
    have ht := hc.tendsto 0
    rw [Real.zero_rpow hgap.ne', mul_zero] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hδK⟩ := (hpos.and (hmod.eventually (Iio_mem_nhds hε))).exists
  change 0 < δ at hδ
  change 2*K*δ^(1/2 - β) < ε at hδK
  have htol : 0 < ε * δ^β / 2 := half_pos (mul_pos hε (Real.rpow_pos_of_pos hδ _))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim _ htol] with n hn
  intro x hx y hy
  by_cases hxy : |x-y| ≤ δ
  · have hs : 2*K*|x-y|^(1/2 - β) ≤ ε :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hxy hgap.le)
        (mul_nonneg (by norm_num) hK)).trans hδK.le
    rw [sub_sub_sub_comm]
    calc
      _ ≤ |f n x - f n y| + |g x - g y| := abs_sub _ _
      _ ≤ K * |x-y|^((1:ℝ)/2) + K * |x-y|^((1:ℝ)/2) :=
        add_le_add (hh n x hx y hy) (hg x hx y hy)
      _ = (2*K*|x-y|^(1/2 - β)) * |x-y|^β := by
        rw [mul_assoc (2*K), ← Real.rpow_add_of_nonneg (abs_nonneg _) hgap.le hβ.le,
          sub_add_cancel]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg (abs_nonneg _) _)
  · have hfar := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hδ.le (le_of_not_ge hxy) hβ.le) hε.le
    have ha := hn x hx
    have hb := hn y hy
    rw [dist_comm,Real.dist_eq] at ha hb
    exact (abs_sub _ _).trans (by linarith only [ha,hb,hfar])

/-- Arzelà–Ascoli followed by subcritical interpolation. The same subsequence
works simultaneously for every 0 < β < 1/2. -/
theorem dls_half_holder_compact (hK : 0 ≤ K)
    (hc : ∀ n, ContinuousOn (f n) (Icc 0 1))
    (hb : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, |f n x| ≤ M)
    (hh : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |f n x - f n y| ≤ K * |x-y|^((1:ℝ)/2)) :
    ∃ (σ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono σ ∧ ContinuousOn g (Icc 0 1) ∧
      TendstoUniformlyOn (f ∘ σ) g atTop (Icc 0 1) ∧
      ∀ β : ℝ, 0 < β → β < 1/2 → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
          |(f (σ n) x - g x) - (f (σ n) y - g y)| ≤ ε * |x-y|^β := by
  let I := Icc (0 : ℝ) 1
  let F (n : ℕ) : BoundedContinuousFunction I ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨I.domRestrict (f n), (hc n).domRestrict⟩
  have hbd (p : BoundedContinuousFunction I ℝ) (x : I) (hp : p ∈ range F) :
      p x ∈ Icc (-M) M := by
    obtain ⟨n,rfl⟩ := hp
    exact abs_le.mp (hb n x x.2)
  have he : Equicontinuous ((↑) : range F → I → ℝ) := by
    intro x
    apply Metric.equicontinuousAt_iff_right.mpr
    intro ε hε
    have hcont : Continuous (fun y : I => K * (dist x y)^((1:ℝ)/2)) :=
      continuous_const.mul ((Real.continuous_rpow_const (by norm_num)).comp
        (continuous_const.dist continuous_id))
    have hsmall := (hcont.tendsto x).eventually (Iio_mem_nhds (show
        K * (dist x x)^((1:ℝ)/2) < ε by simpa [Real.zero_rpow] using hε))
    filter_upwards [hsmall] with y hy
    rintro ⟨p,n,rfl⟩
    change dist (f n x) (f n y) < ε
    rw [Real.dist_eq]
    apply lt_of_le_of_lt (hh n x x.2 y y.2)
    change K * (dist (x : ℝ) (y : ℝ))^((1:ℝ)/2) < ε at hy
    rwa [Real.dist_eq] at hy
  have hcompact := BoundedContinuousFunction.arzela_ascoli _ isCompact_Icc (range F) hbd he
  obtain ⟨G,_,σ,hσ,hG⟩ := hcompact.tendsto_subseq
    (x := F) (fun n => subset_closure (mem_range_self n))
  let g (x : ℝ) := if hx : x ∈ I then G ⟨x,hx⟩ else 0
  have hlim : TendstoUniformlyOn (f ∘ σ) g atTop I := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hG) ε hε] with n hn
    intro x hx
    rw [show g x = G ⟨x,hx⟩ from dite_eq_left hx]
    exact hn ⟨x,hx⟩
  exact ⟨σ,g,hσ,hlim.continuousOn (Eventually.of_forall fun n => hc (σ n)).frequently,
    hlim,fun _ hβ hlt _ hε => dls_subcritical_interpolation hK (fun n => hh (σ n)) hlim hβ hlt hε⟩


attribute [local instance] matchingMetric

/-- Specialize Proposition 1.2 to a one-sheeted real map. The exponent
1/2 is attained in the estimate itself. -/
theorem dls_scalar_interval_half_holder {u B : ℝ → ℝ} (hc : ContinuousOn u (Icc 0 1))
    (hs : IsIntervalSobolevBound 0 1 2 (fun x => Sym.replicate 1 (u x)) B)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    |u x - u y| ≤ (eLpNorm B 2 (volume.restrict (Icc (0 : ℝ) 1))).toReal *
      |x-y|^((1:ℝ)/2) := by
  have hiso : Isometry (fun t : ℝ => Sym.replicate 1 t) :=
    Isometry.of_dist_eq matchingDist_one_replicate
  obtain ⟨F,_,_,_,_,hrep,hholder,_⟩ :=
    dls_interval_sobolev_selection zero_lt_one (by norm_num) hs
  have he := hrep _ (hiso.continuous.comp_continuousOn hc) EventuallyEq.rfl
  have h := hholder x hx y hy
  rw [he hx, he hy, Function.comp_apply, Function.comp_apply, matchingDist_one_replicate,
    Real.dist_eq, show (1:ℝ) - 1/(2:ℝ≥0∞).toReal = 1/2 by norm_num] at h
  exact h

private theorem exists_le_unit_L2 {u : ℝ → ℝ} (hc : ContinuousOn u (Icc 0 1)) :
    ∃ y ∈ Icc (0 : ℝ) 1, |u y| ≤ (eLpNorm u 2 (volume.restrict (Icc (0 : ℝ) 1))).toReal := by
  let I := Icc (0 : ℝ) 1
  have hI : volume I = 1 := by simp [I, Real.volume_Icc]
  have : IsProbabilityMeasure (volume.restrict I) := ⟨by rw [Measure.restrict_apply_univ,hI]⟩
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hu : MemLp u 2 (volume.restrict I) :=
    MemLp.of_bound (hc.aestronglyMeasurable measurableSet_Icc) C
      ((ae_restrict_mem measurableSet_Icc).mono hC)
  have h1 := eLpNorm_le_eLpNorm_of_exponent_le (f := u) (μ := volume.restrict I)
    (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
  have hi := ENNReal.toReal_mono hu.eLpNorm_ne_top h1
  rw [eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hu.aestronglyMeasurable] at hi
  have hi' : IntegrableOn (fun x => ‖u x‖) I := (hu.integrable (by norm_num)).norm
  obtain ⟨y,hy,hval⟩ := exists_le_setAverage (by simp [hI] : volume I ≠ 0) (by simp [hI]) hi'
  rw [Real.norm_eq_abs, setAverage_eq, measureReal_def, hI, ENNReal.toReal_one, inv_one,
    one_smul] at hval
  exact ⟨y,hy,hval.trans hi⟩

/-- Corrected compactness part of DLS Proposition 2.11(iii), Remark 4.7
for continuous representatives in the case m = Q = 1, p = 2. The L²
bounds are on the scalar value and on a common weak derivative majorant
of all distance probes. No pointwise or Hölder bound is assumed. -/
theorem dls_interval_subcritical_compact {B : ℕ → ℝ → ℝ}
    (hc : ∀ n, ContinuousOn (f n) (Icc 0 1))
    (hs : ∀ n, IsIntervalSobolevBound 0 1 2 (fun x => Sym.replicate 1 (f n x)) (B n))
    (hb : ∃ C : ℝ, ∀ n, (eLpNorm (f n) 2 (volume.restrict (Icc (0 : ℝ) 1))).toReal +
      (eLpNorm (B n) 2 (volume.restrict (Icc (0 : ℝ) 1))).toReal ≤ C) :
    ∃ (σ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono σ ∧ ContinuousOn g (Icc 0 1) ∧
      TendstoUniformlyOn (f ∘ σ) g atTop (Icc 0 1) ∧
      ∀ β : ℝ, 0 < β → β < 1/2 → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
          |(f (σ n) x - g x) - (f (σ n) y - g y)| ≤ ε * |x-y|^β := by
  obtain ⟨C,hC⟩ := hb
  have hK (n) : (eLpNorm (B n) 2 (volume.restrict (Icc (0 : ℝ) 1))).toReal ≤ C :=
    (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans (hC n)
  apply dls_half_holder_compact (M := C) (ENNReal.toReal_nonneg.trans (hK 0)) hc
  · intro n x hx
    obtain ⟨y,hy,hy'⟩ := exists_le_unit_L2 (hc n)
    have hxy : |x-y| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have hdiff := (dls_scalar_interval_half_holder (hc n) (hs n) x hx y hy).trans
      (mul_le_of_le_one_right ENNReal.toReal_nonneg
        (Real.rpow_le_one (abs_nonneg _) hxy (by norm_num)))
    have htriangle : |f n x| ≤ |f n y| + |f n x - f n y| := by
      simpa only [add_sub_cancel] using abs_add_le (f n y) (f n x - f n y)
    exact htriangle.trans ((add_le_add hy' hdiff).trans (hC n))
  · intro n x hx y hy
    exact (dls_scalar_interval_half_holder (hc n) (hs n) x hx y hy).trans
      (mul_le_mul_of_nonneg_right (hK n) (Real.rpow_nonneg (abs_nonneg _) _))

end LeanGeometry.QValued
