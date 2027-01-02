module

public import LeanGeometry.Ilmanen1995.ShrinkerExtinction
import LeanGeometry.Ilmanen1995.ShrinkerSelfSimilarity

/-! # Formula (16) after extinction

Brakke's inequality in Ilmanen (1995), p. 12 uses compactly supported
spatial C¹ tests. The positivity-domain conditions following (16) hold at
every slice of a shrinker stopped by zero at the extinction time.
-/

noncomputable section
namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {ν : ℝ → Measure E} {θ : E → ℝ} {P : ℝ → E → SurfacePlane E}

/-- The continuation is zero at the singular time and thereafter. -/
@[expose] public def extinguished (ν : ℝ → Measure E) (s t : ℝ) : Measure E :=
  if t < s then ν (t-s) else 0

/-- The finite branch of the convention below (16), at a single time. -/
@[expose] public def HasSpatialBrakkeData (μ : Measure E) (Q : E → SurfacePlane E)
    (H : E → E) (φ : E → ℝ) : Prop :=
  let U := {x | 0 < φ x}
  let m := μ.restrict U
  let δ := m.withDensityᵥ (fun x ↦ -H x)
  m.Regular ∧ (∀ᵐ x ∂m, ∃ b : ℝ, 0 < b ∧ VagueMeasureTendsto
    (fun r ↦ parabolicAreaRescale x r m) (𝓝[>] 0) (ENNReal.ofReal b • (Q x).area)) ∧
  IsFiniteMeasure δ.variation ∧ δ.variation ≪ m ∧
  (∀ Y : E → E, ContDiff ℝ 1 Y → tsupport Y ⊆ U →
    δ.Integrable Y ∧ (∫ x, surfaceVarifoldDivergence Y (x,Q x) ∂μ) =
      ∫ᵛ x, Y x ∂[innerSL ℝ; δ]) ∧
  Integrable (fun x ↦ φ x * ‖H x‖^2) μ

/-- A sufficient condition for (16) on the entire line. It keeps the same
tangent and curvature fields in the first variation and the time integral. -/
@[expose] public def HasSpatialBrakkeEvolution (μ : ℝ → Measure E)
    (Q : ℝ → E → SurfacePlane E) (H : ℝ → E → E) : Prop :=
  Measurable μ ∧ (∀ t, (μ t).Regular) ∧
  ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → 0 ≤ φ →
  let f (t : ℝ) (x : E) :=
    -φ x * ‖H t x‖^2 + ⟪H t x,gradient φ x - (Q t x).val (gradient φ x)⟫_ℝ
  let B (t : ℝ) := ∫ x, f t x ∂μ t
  (∀ t, HasSpatialBrakkeData (μ t) (Q t) (H t) φ ∧ Integrable (f t) (μ t)) ∧
  ∀ a b, a ≤ b → IntervalIntegrable B volume a b ∧
    (∫ x, φ x ∂μ b) ≤ (∫ x, φ x ∂μ a) + ∫ t in a..b, B t

omit [IsFiniteMeasureOnCompacts W] in
private theorem measurable_extinguished (he : HasRectifiableShrinkerEvolution W ν θ P)
    (s : ℝ) : Measurable (extinguished ν s) := by
  refine measurable_of_restrict_of_restrict_compl (measurableSet_Iio (a := s)) ?_ ?_
  · let g (u : Iio s) : Iio (0 : ℝ) := ⟨u.val-s,sub_neg.mpr u.property⟩
    have hg : Measurable g := (measurable_subtype_coe.sub_const s).subtype_mk
    rw [show (Iio s).domRestrict (extinguished ν s) = (fun t : Iio (0:ℝ) ↦ ν t) ∘ g by
      ext1 t
      exact ite_eq_left t.property]
    exact he.measurable_area.comp hg
  · rw [show (Iio s)ᶜ.domRestrict (extinguished ν s) = (fun _ ↦ 0) by
      ext1 t
      exact ite_eq_right t.property]
    exact measurable_const

private theorem data_zero (Q : E → SurfacePlane E) (H : E → E) (φ : E → ℝ) :
    HasSpatialBrakkeData 0 Q H φ := by
  have hz : (0 : Measure E).withDensityᵥ (fun x ↦ -H x) = 0 := by
    ext S hS
    rw [withDensityᵥ_apply (by simp) hS,Measure.restrict_zero,integral_zero_measure]
    simp
  simp only [HasSpatialBrakkeData,Measure.restrict_zero,hz,VectorMeasure.variation_zero]
  refine ⟨inferInstance, by simp, inferInstance, Measure.absolutelyContinuous_refl _,?_,by simp⟩
  intro Y _ _
  constructor
  · change Integrable Y (0 : VectorMeasure E E).variation
    simp
  simp

private theorem shifted_inequality (he : HasRectifiableShrinkerEvolution W ν θ P)
    (hw : IsWeakStaticSurfaceShrinker W)
    (hm : ∀ K : Set E, IsCompact K → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t < 0, ν t K ≤ C)
    (s : ℝ) {φ : E → ℝ} (hd : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hp : 0 ≤ φ)
    {B : ℝ → ℝ} (hl : ∀ t < s, B t = shrinkerTestRate ν P φ (t-s))
    (hr : ∀ t ≥ s, B t = 0) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable B volume a b ∧
      (∫ x, φ x ∂extinguished ν s b) ≤ (∫ x, φ x ∂extinguished ν s a) + ∫ t in a..b, B t := by
  let R := shrinkerTestRate ν P φ
  have h0 (c : ℝ) (hc : s ≤ c) (hcb : c ≤ b) :
      IntervalIntegrable B volume c b ∧ (∫ t in c..b, B t) = 0 := by
    have hz : EqOn B (fun _ ↦ 0) (uIoo c b) := by
      rw [uIoo_of_le hcb]
      exact fun t ht ↦ hr t (hc.trans ht.1.le)
    exact ⟨intervalIntegrable_const.congr_uIoo hz.symm,
      (intervalIntegral.integral_congr_uIoo hz).trans (by simp)⟩
  by_cases ha : a < s
  · have hpre (c : ℝ) (hac : a ≤ c) (hcs : c ≤ s)
        (hi : IntervalIntegrable R volume (a-s) (c-s)) :
        IntervalIntegrable B volume a c ∧ (∫ t in a..c, B t) = ∫ t in a-s..c-s, R t := by
      have htr : EqOn B (fun t ↦ R (t-s)) (uIoo a c) := by
        rw [uIoo_of_le hac]
        exact fun t ht ↦ hl t (ht.2.trans_le hcs)
      have hi' := hi.comp_sub_right s
      rw [sub_add_cancel,sub_add_cancel] at hi'
      exact ⟨hi'.congr_uIoo htr.symm, (intervalIntegral.integral_congr_uIoo htr).trans
        (intervalIntegral.integral_comp_sub_right R s)⟩
    by_cases hb : b < s
    · obtain ⟨_,hi,heq⟩ := he.intervalIntegral_mass hw (sub_le_sub_right hab s)
        (sub_neg.mpr hb) hd hc
      obtain ⟨hbi,hbe⟩ := hpre b hab hb.le hi
      refine ⟨hbi,?_⟩
      rw [extinguished,ite_eq_left hb,extinguished,ite_eq_left ha,hbe]
      exact heq.le
    · have hi := he.integrable_to_extinction hw hm (sub_neg.mpr ha) hd hc
      obtain ⟨hsi,hse⟩ := hpre s ha.le le_rfl (by rwa [sub_self])
      obtain ⟨hbi,hbe⟩ := h0 s le_rfl (le_of_not_gt hb)
      refine ⟨hsi.trans hbi,?_⟩
      rw [extinguished,ite_eq_right hb,extinguished,ite_eq_left ha,integral_zero_measure,
        ← intervalIntegral.integral_add_adjacent_intervals hsi hbi,hbe,add_zero,hse,sub_self]
      exact he.drop_at_extinction hw hm (sub_neg.mpr ha) hd hc hp
  obtain ⟨hi,hz⟩ := h0 a (le_of_not_gt ha) hab
  refine ⟨hi,?_⟩
  simp only [extinguished,ite_eq_right ha,ite_eq_right (not_lt.mpr ((le_of_not_gt ha).trans hab)),hz,
    add_zero,le_refl]

/-- After any time translation and zero continuation this is a measurable
Radon family satisfying the finite, spatial form of Brakke's inequality
at every pair of endpoints. -/
public theorem HasRectifiableShrinkerEvolution.spatialBrakke_extinguished
    (he : HasRectifiableShrinkerEvolution W ν θ P) (hw : IsWeakStaticSurfaceShrinker W)
    (hm : ∀ K : Set E, IsCompact K → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t < 0, ν t K ≤ C)
    (s : ℝ) :
    HasSpatialBrakkeEvolution (extinguished ν s) (fun t ↦ P (t-s))
      (fun t x ↦ weakShrinkerLiftedMeanCurvature (t-s) (x,P (t-s) x)) := by
  refine ⟨measurable_extinguished he s,fun t ↦ ?_,?_⟩
  · rw [extinguished]
    split
    · exact (he.2 _ (sub_neg.mpr ‹t < s›)).1
    · infer_instance
  intro φ hd hc hp f B
  refine ⟨fun t ↦ ?_,fun a b hab ↦ shifted_inequality he hw hm s hd hc hp (B := B) ?_ ?_ hab⟩
  · by_cases ht : t < s
    · rw [extinguished,ite_eq_left ht]
      exact ⟨he.positive_test_domain (sub_neg.mpr ht) hd hc,
        (he.brakke_equality hw le_rfl (sub_neg.mpr ht) hd hc).1 _ (left_mem_Icc.mpr le_rfl)⟩
    rw [extinguished,ite_eq_right ht]
    exact ⟨data_zero _ _ _,by simp⟩
  · intro t ht
    dsimp only [B,shrinkerTestRate]
    rw [extinguished,ite_eq_left ht]
    apply integral_congr_ae
    refine .of_forall fun x ↦ ?_
    let H := weakShrinkerLiftedMeanCurvature (t-s) (x,P (t-s) x)
    obtain ⟨_,_,_,_,_,hn,_⟩ := he.2 _ (sub_neg.mpr ht)
    obtain ⟨K,_,hK⟩ := (P (t-s) x).property
    have heq : K.starProjection H = 0 := by rw [hK]; exact hn x
    change -φ x * ‖H‖^2 + ⟪H,gradient φ x - (P (t-s) x).val (gradient φ x)⟫_ℝ =
      fderiv ℝ φ x H - φ x * ‖H‖^2
    rw [inner_sub_right,← hK,← K.inner_starProjection_left_eq_right,heq,inner_zero_left,sub_zero,
      real_inner_comm,inner_gradient_left,neg_mul,add_comm,sub_eq_add_neg]
  · intro t ht
    simp [B,extinguished,not_lt.mpr ht]

end LeanGeometry.Ilmanen1995
