module

public import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
public import LeanGeometry.GMT.QValued.DLSApproxMaximal
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.Analysis.Convex.Measure
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Integral.Average

/-! # Pointwise Sobolev estimates on bounded convex domains

On a convex patch, compare the averages on intersections with nested
balls. The lower density comes from contracting the whole patch about
the centre. Poincaré–Wirtinger bounds the difference of consecutive
averages and Lebesgue differentiation identifies their limit.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Metric Set Topology Module TopologicalSpace
open TauCeti
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E}

private theorem dls_density_convex (hc : Convex ℝ (Ω : Set E))
    (hb : Bornology.IsBounded (Ω : Set E)) (hne : (Ω : Set E).Nonempty) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ 2 * diam (Ω : Set E) →
      a * r ^ finrank ℝ E ≤ μ.real ((Ω : Set E) ∩ ball x r) := by
  let D := 2 * diam (Ω : Set E) + 1
  have hd : 0 < D := by unfold D; positivity
  have hm := ENNReal.toReal_pos (Ω.isOpen.measure_pos μ hne).ne' hb.measure_lt_top.ne
  refine ⟨μ.real Ω / D ^ finrank ℝ E, div_pos hm (by positivity), ?_⟩
  intro x hx r hr hrD
  have H : AffineMap.homothety x (r/D) '' (Ω : Set E) ⊆ (Ω : Set E) ∩ ball x r := by
    rintro _ ⟨y,hy,rfl⟩
    constructor
    · rw [AffineMap.homothety_eq_lineMap]
      exact hc.lineMap_mem hx hy ⟨by positivity,(div_le_one hd).mpr (by unfold D; linarith)⟩
    · rw [mem_ball,dist_eq_norm,AffineMap.homothety_apply,vsub_eq_sub,vadd_eq_add,
        add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < r/D),
        ← dist_eq_norm]
      have h := dist_le_diam_of_mem hb hy hx
      calc
        _ < r/D * D := by gcongr; unfold D; linarith [dist_nonneg (x := y) (y := x)]
        _ = r := div_mul_cancel₀ _ hd.ne'
  refine le_trans ?_ (measureReal_mono H (ne_top_of_le_ne_top hb.measure_lt_top.ne
    (measure_mono inter_subset_left)))
  rw [measureReal_def,measureReal_def, Measure.addHaar_image_homothety, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity : 0 < (r/D)^finrank ℝ E),
    div_pow]
  exact le_of_eq (by ring)

private theorem avg_limit {f : E → ℝ} (hf : IntegrableOn f (Ω : Set E) μ) :
    ∀ᵐ x ∂μ.restrict (Ω : Set E), Tendsto (fun r =>
      ⨍ y in (Ω : Set E) ∩ ball x r, f y ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
  have hi := (integrable_indicator_iff Ω.isOpen.measurableSet).mpr hf
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
    ae_restrict_of_ae (IsUnifLocDoublingMeasure.ae_tendsto_average μ hi.locallyIntegrable 1)]
    with x hx hlim
  have h := hlim (fun _ => x) id tendsto_id
    (by filter_upwards [self_mem_nhdsWithin] with r hr using by simpa using (le_of_lt hr))
  rw [indicator_of_mem hx] at h
  apply h.congr'
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hcb : closedBall x r ⊆ (Ω : Set E) :=
    (closedBall_subset_ball hr.2).trans hsub
  have hae : closedBall x r =ᵐ[μ] ball x r := by
    filter_upwards [show ∀ᵐ y ∂μ, y ∉ sphere x r from
      compl_mem_ae_iff.mpr (μ.addHaar_sphere_of_ne_zero x hr.1.ne')] with y hy
    exact propext ((le_iff_lt_or_eq).trans (or_iff_left hy))
  rw [inter_eq_self_of_subset_right (ball_subset_closedBall.trans hcb)]
  change (⨍ y in closedBall x r, (Ω : Set E).indicator f y ∂μ) = _
  rw [Measure.restrict_congr_set hae]
  exact average_congr ((ae_restrict_mem measurableSet_ball).mono fun y hy =>
    indicator_of_mem (hcb (ball_subset_closedBall hy)) _)

private theorem avg_gap {V : Opens E} (hc : Convex ℝ (V : Set E))
    (hb : Bornology.IsBounded (V : Set E)) (hv : V ≤ Ω)
    {S : Set E} (hsub : S ⊆ (V : Set E)) (hs : μ S ≠ 0)
    (w : W1p μ Ω 1) :
    |(⨍ x in S, W1p.value w x ∂μ) - ⨍ x in (V : Set E), W1p.value w x ∂μ| ≤
      (μ.real S)⁻¹ * (μ.real (ball 0 1) * diam (V : Set E) ^ (finrank ℝ E + 1) /
        μ.real V * ∫ x in (V : Set E), ‖W1p.gradient w x‖ ∂μ) := by
  have h0 := (lt_of_lt_of_le (pos_iff_ne_zero.mpr hs) (measure_mono hsub)).ne'
  have ht := hb.measure_lt_top (μ := μ)
  let : IsFiniteMeasure (μ.restrict (V : Set E)) := isFiniteMeasure_restrict.mpr ht.ne
  let v := W1p.restrictL hv w
  have hf := W1p.value_restrictL_ae hv w
  have hg := W1p.gradient_restrictL_ae hv w
  have hi := (Lp.memLp (W1p.value v)).integrable (by simp)
  have hi' := (Lp.memLp (W1p.gradient v)).integrable (by simp)
  let c := ⨍ x in (V : Set E), W1p.value v x ∂μ
  have hP := W1p.eLpNorm_value_sub_setAverage_le_of_convex ENNReal.one_ne_top hc hb
    V.isOpen.measurableSet.nullMeasurableSet (Subset.refl _) h0 v
  have h : (∫ x in (V : Set E), ‖W1p.value v x - c‖ ∂μ) ≤
      μ.real (ball 0 1) * diam (V : Set E) ^ (finrank ℝ E + 1) / μ.real V *
        ∫ x in (V : Set E), ‖W1p.gradient v x‖ ∂μ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_norm_eq_lintegral_enorm (f := fun x => W1p.value v x - c) (hi.sub (integrable_const c)),
      ENNReal.ofReal_mul (by positivity),ofReal_integral_norm_eq_lintegral_enorm hi']
    rw [Lp.enorm_def,eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable _),
      eLpNorm_one_eq_lintegral_enorm (f := fun x => W1p.value v x - c) ((Lp.aestronglyMeasurable (W1p.value v)).sub
        aestronglyMeasurable_const)] at hP
    exact hP
  rw [← average_congr (hf.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))),
    ← average_congr hf,← integral_congr_ae (f := fun x => ‖W1p.gradient v x‖)
      (g := fun x => ‖W1p.gradient w x‖) (hg.mono fun _ hx => congrArg norm hx),← Real.norm_eq_abs]
  refine (TauCeti.norm_setAverage_sub_le_of_subset hsub hs ht.ne hi c).trans ?_
  rw [setAverage_eq,smul_eq_mul,← mul_assoc]
  have hpos : 0 < μ.real V := ENNReal.toReal_pos h0 ht.ne
  have he : μ.real V / μ.real S * (μ.real V)⁻¹ = (μ.real S)⁻¹ := by
    rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ hpos.ne',one_mul]
  rw [he]
  exact mul_le_mul_of_nonneg_left h (by positivity)

private theorem telescope {f : ℝ → ℝ} {a R L : ℝ} (hR : 0 < R) (hL : 0 ≤ L)
    (hlim : Tendsto f (𝓝[>] 0) (𝓝 a))
    (hs : ∀ r, 0 < r → r ≤ R → |f (r/2) - f r| ≤ L*r) :
    |a - f R| ≤ 2*L*R := by
  let r (n : ℕ) := R * ((1:ℝ)/2)^n
  have hpos (n : ℕ) : 0 < r n := by unfold r; positivity
  have hl : Tendsto r atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa [r] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)).const_mul R,
      Eventually.of_forall hpos⟩
  apply le_of_tendsto (((hlim.comp hl).sub_const (f R)).abs)
  refine Eventually.of_forall fun n => ?_
  change |f (r n) - f R| ≤ _
  have h : |f (r n) - f R| ≤ 2*L*(R - r n) := by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [show r (n+1) = r n/2 by unfold r; rw [pow_succ]; ring]
      refine (abs_sub_le _ (f (r n)) _).trans ((add_le_add (hs _ (hpos n) ?_) ih).trans_eq
        (by ring))
      exact mul_le_of_le_one_right hR.le
        (pow_le_one₀ (by norm_num) (by norm_num))
  exact h.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (hpos n).le) (by positivity))

/-- The gradient integral over a ball of radius r is at most L rⁿ.
This is the unnormalized local bound used for changes of coordinates. -/
@[expose] def DLSLocalGradient (w : W1p μ Ω 1) (x : E) (L : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r →
    ∫ y in (Ω : Set E) ∩ ball x r, ‖W1p.gradient w y‖ ∂μ ≤ L * r ^ finrank ℝ E

/-- Pointwise estimate at good points on a bounded convex patch. The
exceptional null set depends on w and works for every threshold L. -/
theorem dls_convex_hajlasz (μ : Measure E) [μ.IsAddHaarMeasure]
    (hc : Convex ℝ (Ω : Set E)) (hb : Bornology.IsBounded (Ω : Set E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : W1p μ Ω 1, ∃ S : Set E, S ⊆ Ω ∧
      (∀ᵐ x ∂μ.restrict (Ω : Set E), x ∈ S) ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ L : ℝ, 0 ≤ L → DLSLocalGradient w x L → DLSLocalGradient w y L →
        |W1p.value w x - W1p.value w y| ≤ C * L * dist x y := by
  rcases (Ω : Set E).eq_empty_or_nonempty with he|hne
  · refine ⟨0,le_rfl,fun _ => ⟨∅,empty_subset _,?_,by simp⟩⟩
    simp [he]
  obtain ⟨a,ha,hden⟩ := dls_density_convex (μ := μ) hc hb hne
  let N := finrank ℝ E
  let A := μ.real (ball 0 1) * 2^(N+1) * 2^N / a^2
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨8*A,by positivity,fun w => ?_⟩
  let B (x : E) (r : ℝ) : Set E := (Ω : Set E) ∩ ball x r
  let u (x : E) (r : ℝ) := ⨍ z in B x r, W1p.value w z ∂μ
  let S := {x | x ∈ Ω ∧ Tendsto (u x) (𝓝[>] 0) (𝓝 (W1p.value w x))}
  let : IsFiniteMeasure (μ.restrict (Ω : Set E)) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hint := (Lp.memLp (W1p.value w)).integrable (by simp)
  refine ⟨S,fun _ h => h.1, (ae_restrict_mem Ω.isOpen.measurableSet).and
    (avg_limit (Ω := Ω) hint), ?_⟩
  intro x hx y hy L hL hG hG'
  have hstep (x y : E) (hx : x ∈ Ω) (hy : y ∈ Ω) (hxG : DLSLocalGradient w x L)
      (r : ℝ) (hr : 0 < r) (hrd : r ≤ 2 * diam (Ω : Set E)) (hd : dist y x ≤ r/2) :
      |u y (r/2) - u x r| ≤ A*L*r := by
    let V : Opens E := ⟨B x r,Ω.isOpen.inter isOpen_ball⟩
    have hsub : B y (r/2) ⊆ (V : Set E) := by
      intro z hz
      exact ⟨hz.1,mem_ball.mpr ((dist_triangle z y x).trans_lt
        (by linarith [mem_ball.mp hz.2]))⟩
    have hsmall : a * (r/2)^N ≤ μ.real (B y (r/2)) :=
      hden y hy _ (by positivity) (by linarith)
    have hbig : a * r^N ≤ μ.real V := hden x hx _ hr hrd
    have hpos : μ (B y (r/2)) ≠ 0 :=
      (ENNReal.toReal_pos_iff.mp ((by positivity : 0 < a * (r/2)^N).trans_le hsmall)).1.ne'
    have hdiam : diam (V : Set E) ≤ 2*r := by
      apply diam_le_of_forall_dist_le (by positivity)
      intro z hz z' hz'
      exact (dist_triangle_right z z' x).trans
        (by linarith [mem_ball.mp hz.2,mem_ball.mp hz'.2])
    refine (avg_gap (V := V) (hc.inter (convex_ball x r)) (hb.subset inter_subset_left)
      inter_subset_left hsub hpos w).trans ?_
    calc
      _ ≤ (a * (r/2)^N)⁻¹ * (μ.real (ball 0 1) * (2*r)^(N+1) / (a*r^N) * (L*r^N)) := by
        have hgrad : (∫ z in (V : Set E), ‖W1p.gradient w z‖ ∂μ) ≤ L*r^N := hxG r hr
        gcongr
      _ = _ := by
        unfold A
        rw [div_pow,mul_pow,pow_succ r N]
        field_simp
  have hpt (z : E) (hz : z ∈ S) (hzg : DLSLocalGradient w z L) (r : ℝ) (hr : 0 < r)
      (hrd : r ≤ 2 * diam (Ω : Set E)) :
      |W1p.value w z - u z r| ≤ 2*(A*L)*r :=
    telescope hr (by positivity) hz.2 fun t ht htr =>
      hstep z z hz.1 hz.1 hzg t ht (htr.trans hrd) (by rw [dist_self]; positivity)
  rcases eq_or_ne x y with rfl|hxy
  · simp
  let r := dist x y
  have hr := dist_pos.mpr hxy
  have hrd := dist_le_diam_of_mem hb hx.1 hy.1
  refine (abs_sub_le _ (u x (2*r)) _).trans ((add_le_add
    (hpt x hx hG _ (by unfold r; positivity) (by unfold r; gcongr)) (abs_sub_le _ (u y r) _)).trans ?_)
  have H := hstep x y hx.1 hy.1 hG (2*r) (by unfold r; positivity)
    (by unfold r; gcongr) (by rw [dist_comm]; unfold r; linarith)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), abs_sub_comm] at H
  rw [abs_sub_comm (u y r)]
  refine (add_le_add le_rfl (add_le_add H (hpt y hy hG' r hr (by unfold r; linarith)))).trans_eq ?_
  unfold r
  ring

end LeanGeometry.QValued
