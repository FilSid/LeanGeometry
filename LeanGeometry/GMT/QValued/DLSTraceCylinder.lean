module

public import LeanGeometry.GMT.QValued.Sobolev
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Boundary differentiation in a flat chart

The vertical estimate controls the error relative to the trace above the
same base point. Lebesgue differentiation controls the horizontal error.
This argument allows distorted half-balls sandwiched between two cylinders
with radii comparable to the scale. It also works for a zero-dimensional base.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

variable {n : ℕ}

/-- A cylinder on the positive side of the flat boundary. -/
@[expose] def dlsTraceCylinder (y : Source n) (r : ℝ) : Set (ℝ × Source n) :=
  Ioo 0 r ×ˢ closedBall y r

private theorem cylinder_vol (y : Source n) {r : ℝ} (hr : 0 < r) :
    volume.real (dlsTraceCylinder y r) = r * volume.real (closedBall y r) := by
  change ((volume : Measure ℝ).prod volume).real (Ioo 0 r ×ˢ closedBall y r) = _
  rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
    Real.volume_real_Ioo, sub_zero, max_eq_left hr.le]
  rfl

private theorem cylinder_scale (y : Source n) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    volume.real (dlsTraceCylinder y (t*r)) =
      t ^ (Module.finrank ℝ (Source n) + 1) * volume.real (dlsTraceCylinder y r) := by
  rw [cylinder_vol _ (mul_pos ht hr), cylinder_vol _ hr,
    Measure.addHaar_real_closedBall' _ _ (mul_pos ht hr).le,
    Measure.addHaar_real_closedBall' _ _ hr.le, mul_pow, pow_succ]
  ring

private theorem cylinder_mean (y : Source n) {r : ℝ} (hr : 0 < r) (g : Source n → ℝ) :
    (⨍ z in dlsTraceCylinder y r, g z.2) = ⨍ x in closedBall y r, g x := by
  have hi := setIntegral_prod_mul (μ := volume) (ν := volume)
    (fun _ : ℝ => (1 : ℝ)) g (Ioo 0 r) (closedBall y r)
  simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo,
    sub_zero, max_eq_left hr.le] at hi
  rw [setAverage_eq, setAverage_eq, cylinder_vol _ hr, smul_eq_mul, smul_eq_mul]
  change (r * volume.real (closedBall y r))⁻¹ * (∫ z in Ioo 0 r ×ˢ closedBall y r,
    g z.2 ∂(volume : Measure ℝ).prod volume) = _
  rw [hi, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hr.ne']

private theorem cylinder_integrable {y : Source n} {r : ℝ} {g : Source n → ℝ}
    (hg : IntegrableOn g (closedBall y r)) :
    IntegrableOn (fun z => g z.2) (dlsTraceCylinder y r) := by
  change Integrable (fun z : ℝ × Source n => g z.2)
    (((volume : Measure ℝ).prod volume).restrict (Ioo 0 r ×ˢ closedBall y r))
  rw [← Measure.prod_restrict]
  exact hg.comp_snd _

private theorem mean_le_of_sub {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s t : Set X} {C : ℝ} (hC : 0 ≤ C) (hsub : s ⊆ t)
    (htp : 0 < μ.real t) (hv : μ.real t ≤ C * μ.real s) {f g : X → ℝ}
    (hf : 0 ≤ f) (hm : AEStronglyMeasurable f (μ.restrict s)) (hg : 0 ≤ g) (hi : IntegrableOn g t μ)
    (hle : f ≤ᵐ[μ.restrict s] g) :
    (⨍ z in s, f z ∂μ) ≤ C * ⨍ z in t, g z ∂μ := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have hn : 0 ≤ ∫ z in t, g z ∂μ := integral_nonneg hg
  have he := setIntegral_mono_set hi (Eventually.of_forall hg) (Eventually.of_forall hsub)
  have hfi : IntegrableOn f s μ :=
    (hi.mono_set hsub).mono' hm (hle.mono fun x hx => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hf x)]; exact hx)
  have hi' := (integral_mono_ae hfi (hi.mono_set hsub) hle).trans he
  by_cases hs : μ.real s = 0
  · rw [hs, inv_zero, zero_mul]
    exact mul_nonneg (mul_nonneg hC (inv_nonneg.mpr measureReal_nonneg)) hn
  have hp : 0 < μ.real s := lt_of_le_of_ne measureReal_nonneg (Ne.symm hs)
  refine (mul_le_mul_of_nonneg_left hi' (inv_nonneg.mpr hp.le)).trans
    (mul_le_mul_of_nonneg_right ?_ hn)
  rw [← div_eq_mul_inv, le_div_iff₀ htp, inv_mul_le_iff₀ hp, mul_comm (μ.real s)]
  exact hv

private theorem cylinder_ratio (y : Source n) {l L r : ℝ} (hl : 0 < l) (hL : 0 < L)
    (hr : 0 < r) {s : Set (ℝ × Source n)} (h : dlsTraceCylinder y (l*r) ⊆ s)
    (hs : volume s ≠ ∞) :
    volume.real (dlsTraceCylinder y (L*r)) ≤
      (L/l) ^ (Module.finrank ℝ (Source n) + 1) * volume.real s := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (measureReal_mono h hs) (by positivity))
  rw [cylinder_scale _ hr hL, cylinder_scale _ hr hl, ← mul_assoc, ← mul_pow,
    div_mul_cancel₀ _ hl.ne']

private theorem cylinder_mean_bound {a F : Source n → ℝ} {u : ℝ × Source n → ℝ}
    (ha : LocallyIntegrable a volume) (hF : LocallyIntegrable F volume)
    (hu : AEStronglyMeasurable u (volume.restrict {z : ℝ × Source n | 0 < z.1}))
    (y : Source n) {r C : ℝ} (hr : 0 < r) {s : Set (ℝ × Source n)} (hs : MeasurableSet s)
    (he : ∀ᵐ z ∂volume.restrict {z : ℝ × Source n | 0 < z.1},
      z.1 < r → |u z - a z.2| ≤ F z.2)
    (hsub : s ⊆ dlsTraceCylinder y r) (hC : 0 ≤ C)
    (hv : volume.real (dlsTraceCylinder y r) ≤ C * volume.real s) :
    (⨍ z in s, |u z - a y|) ≤
      C * ((⨍ x in closedBall y r, |F x|) +
        (⨍ x in closedBall y r, ‖a x - a y‖)) := by
  have hb : 0 < volume.real (closedBall y r) := ENNReal.toReal_pos
    (measure_closedBall_pos volume y hr).ne' (measure_closedBall_lt_top.ne)
  have hc : 0 < volume.real (dlsTraceCylinder y r) := by
    rw [cylinder_vol _ hr]
    exact mul_pos hr hb
  have h₁ := (hF.integrableOn_isCompact (isCompact_closedBall y r)).abs
  have h₂ := ((ha.integrableOn_isCompact (isCompact_closedBall y r)).sub
    (integrableOn_const (C := a y) measure_closedBall_lt_top.ne)).norm
  let g (x : Source n) := |F x| + ‖a x - a y‖
  have hi : IntegrableOn g (closedBall y r) := h₁.add h₂
  have ht : s ⊆ {z : ℝ × Source n | 0 < z.1} := fun _ hz => (hsub hz).1.1
  have hle : (fun z => |u z - a y|) ≤ᵐ[volume.restrict s] fun z => g z.2 := by
    filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae_restrict_of_subset ht he] with z hz hx
    dsimp [g]
    refine (abs_sub_le _ (a z.2) _).trans (add_le_add ?_ (Real.norm_eq_abs _).ge)
    exact (hx (hsub hz).1.2).trans (le_abs_self _)
  have hu' := hu.mono_measure (Measure.restrict_mono ht (le_refl _))
  refine (mean_le_of_sub hC hsub hc hv (fun _ => abs_nonneg _)
    (hu'.sub aestronglyMeasurable_const).norm
    (fun z => by dsimp [g]; positivity) (cylinder_integrable hi) hle).trans_eq ?_
  rw [cylinder_mean y hr g]
  have h₂' : IntegrableOn (fun x => ‖a x - a y‖) (closedBall y r) := h₂
  unfold g
  rw [setAverage_fun_add h₁ h₂']

/-- Differentiation for a countable family of normal error bounds.
This form includes exponent one, where there need not be any positive
power of the normal height in the bound. -/
theorem dls_cylinder_differentiation_all {a : Source n → ℝ} {F : ℕ → Source n → ℝ}
    {u : ℝ × Source n → ℝ}
    (ha : LocallyIntegrable a volume) (hF : ∀ k, LocallyIntegrable (F k) volume)
    (hf : ∀ᵐ y ∂volume, Tendsto (fun k => F k y) atTop (𝓝 0))
    (hu : AEStronglyMeasurable u (volume.restrict {z : ℝ × Source n | 0 < z.1}))
    (he : ∀ k : ℕ, ∀ᵐ z ∂volume.restrict {z : ℝ × Source n | 0 < z.1},
      z.1 < 1 / ((k : ℝ)+1) → |u z - a z.2| ≤ F k z.2) :
    ∀ᵐ y ∂volume, ∀ (s : ℝ → Set (ℝ × Source n)) (l L : ℝ), 0 < l → 0 < L →
      (∀ r > 0, MeasurableSet (s r) ∧ volume (s r) ≠ ∞ ∧
        dlsTraceCylinder y (l*r) ⊆ s r ∧ s r ⊆ dlsTraceCylinder y (L*r)) →
      Tendsto (fun r => ⨍ z in s r, |u z - a y|) (𝓝[>] 0) (𝓝 0) := by
  have hF' (k : ℕ) : LocallyIntegrable (fun x => |F k x|) volume :=
    fun x => (hF k x).norm
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume ha 1,
    ae_all_iff.mpr fun k => IsUnifLocDoublingMeasure.ae_tendsto_average
      volume (hF' k) 1,hf] with y h₁ h₂ h₃
  intro s l L hl hL hs
  have ht : Tendsto (fun r : ℝ => L*r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero,id_eq] using
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0)).const_mul L
    · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hL hr
  have hm : ∀ᶠ r : ℝ in 𝓝[>] 0, y ∈ closedBall y (1 * (L*r)) := by
    filter_upwards [self_mem_nhdsWithin] with r hr using
      mem_closedBall_self (mul_nonneg zero_le_one (mul_pos hL hr).le)
  let C := (L/l) ^ (Module.finrank ℝ (Source n) + 1)
  refine tendsto_order.mpr ⟨fun ε hε => Eventually.of_forall
    (fun _ => hε.trans_le (average_nonneg fun _ => abs_nonneg _)),?_⟩
  intro ε hε
  have hlim := h₃.norm.const_mul C
  rw [norm_zero,mul_zero] at hlim
  obtain ⟨k,hk⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  have hleft := ((h₂ k (fun _ => y) _ ht hm).add (h₁ (fun _ => y) _ ht hm)).const_mul C
  rw [add_zero] at hleft
  rw [Real.norm_eq_abs] at hk
  filter_upwards [self_mem_nhdsWithin,hleft.eventually (gt_mem_nhds hk),
    (tendsto_nhdsWithin_iff.mp ht).1.eventually (gt_mem_nhds
      (show (0:ℝ) < 1 / ((k : ℝ) + 1) by positivity))] with r hr he' hsmall
  obtain ⟨hms,hfin,hlo,hup⟩ := hs r hr
  refine lt_of_le_of_lt (cylinder_mean_bound ha (hF k) hu y (mul_pos hL hr) hms ?_ hup
    (by positivity) (cylinder_ratio y hl hL hr hlo hfin)) ?_
  · filter_upwards [he k] with z hz hz'
    exact hz (hz'.trans hsmall)
  · exact he'

/-- A vertical square-root error estimate implies a mean trace on any
measurable family squeezed between positive-sided cylinders. -/
theorem dls_cylinder_differentiation {a F : Source n → ℝ} {u : ℝ × Source n → ℝ}
    (ha : MemLp a 2 volume) (hF : MemLp F 2 volume)
    (hu : AEStronglyMeasurable u (volume.restrict {z : ℝ × Source n | 0 < z.1}))
    (he : ∀ᵐ z ∂volume.restrict {z : ℝ × Source n | 0 < z.1},
      |u z - a z.2| ≤ Real.sqrt z.1 * F z.2) :
    ∀ᵐ y ∂volume, ∀ (s : ℝ → Set (ℝ × Source n)) (l L : ℝ), 0 < l → 0 < L →
      (∀ r > 0, MeasurableSet (s r) ∧ volume (s r) ≠ ∞ ∧
        dlsTraceCylinder y (l*r) ⊆ s r ∧ s r ⊆ dlsTraceCylinder y (L*r)) →
      Tendsto (fun r => ⨍ z in s r, |u z - a y|) (𝓝[>] 0) (𝓝 0) := by
  refine dls_cylinder_differentiation_all
    (F := fun k x => Real.sqrt (1/((k : ℝ)+1)) * |F x|)
    (ha.locallyIntegrable (by norm_num))
    (fun _ => (hF.abs.const_mul _).locallyIntegrable (by norm_num)) ?_ hu ?_
  · filter_upwards with y
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt.mul_const |F y|
  · intro k
    filter_upwards [he] with z hz h
    exact hz.trans ((mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h.le) (abs_nonneg _)))

end LeanGeometry.QValued
