module

public import LeanGeometry.GMT.QValued.Sobolev
import LeanGeometry.GMT.QValued.LipschitzSobolev
import LeanGeometry.GMT.QValued.HirschRetraction
import LeanGeometry.GMT.QValued.DLSMorreyCounterexample
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Holder

/-! # Exponent dependence in the Morrey estimate

The proof of De Lellis–Spadaro Proposition 2.14 allows the constant to
depend on α, while its statement omits α from the list of parameters.
In dimension two, consider the one-valued maps max(‖x‖,ε)^α, where
ε^α = 1/4. Their energy constants on all balls tend to zero as α tends
to zero. Their oscillation on the ball of radius 3/4 stays at least 1/4.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal Topology
attribute [local instance] matchingMetric

private def radialPower (α ε : ℝ) (x : Source 2) : Sym ℝ 1 :=
  Sym.replicate 1 ((max ‖x‖ ε)^α)

private lemma radial_lip {α ε d : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hd : 0 < d)
    {s : Set (Source 2)} (hs : ∀ x ∈ s, d ≤ max ‖x‖ ε) :
    LipschitzOnWith (α * d^(α-1)).toNNReal (radialPower α ε) s := by
  have h : LipschitzOnWith (α * d^(α-1)).toNNReal (fun x : ℝ => x^α) (Ici d) := by
    apply (convex_Ici d).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun x : ℝ => α * x^(α-1))
    · intro x hx
      exact (Real.hasDerivAt_rpow_const (.inl (hd.trans_le hx).ne')).hasDerivWithinAt
    intro x hx
    have hx0 := hd.trans_le hx
    rw [← NNReal.coe_le_coe,coe_nnNorm,Real.norm_of_nonneg (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hd hx (by linarith)) hα.le
  have hnorm : LipschitzWith 1 (fun x : Source 2 => ‖x‖) := by
    simpa using (LipschitzWith.dist_left (0 : Source 2))
  have hm : LipschitzWith 1 (fun x : Source 2 => max ‖x‖ ε) := by
    simpa using hnorm.max (LipschitzWith.const ε)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  change matchingDist _ _ ≤ _
  rw [radialPower,radialPower,matchingDist_one_replicate]
  have h' := h.comp hm.lipschitzOnWith (show MapsTo _ s (Ici d) from hs)
  rw [mul_one] at h'
  exact h'.dist_le_mul x hx y hy

private def radialBound (α ε : ℝ) (x : Source 2) : ℝ :=
  2 * α * (max ‖x‖ ε)^(α-1)

private lemma radial_local {α ε : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε)
    (x : Source 2) :
    ∃ L : ℝ≥0, (L : ℝ) ≤ radialBound α ε x ∧
      ∃ t ∈ 𝓝 x, LipschitzOnWith L (radialPower α ε) t := by
  let d := max ‖x‖ ε
  have hd : 0 < d := hε.trans_le (le_max_right _ _)
  let t := {y : Source 2 | d/2 < max ‖y‖ ε}
  have ht : t ∈ 𝓝 x :=
    (isOpen_lt continuous_const (continuous_norm.max continuous_const)).mem_nhds
      (half_lt_self hd)
  refine ⟨(α * (d/2)^(α-1)).toNNReal,?_,t,ht,radial_lip hα hα1 (half_pos hd)
    (fun _ hy => le_of_lt hy)⟩
  change _ ≤ 2 * α * d^(α-1)
  rw [Real.coe_toNNReal _ (by positivity),Real.rpow_sub hd,Real.rpow_sub (half_pos hd),
    Real.rpow_one,Real.rpow_one]
  field_simp
  exact Real.rpow_le_rpow (half_pos hd).le (half_le_self hd.le) hα.le

private lemma radial_mem {α ε : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε) :
    MemLp (radialBound α ε) 2 (volume.restrict (ball (0 : Source 2) 1)) := by
  let : IsFiniteMeasure (volume.restrict (ball (0 : Source 2) 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hc : Continuous (radialBound α ε) :=
    continuous_const.mul ((continuous_norm.max continuous_const).rpow_const
      (fun x => .inl (hε.trans_le (le_max_right ‖x‖ ε)).ne'))
  apply MemLp.of_bound hc.aestronglyMeasurable (2 * α * ε^(α-1))
  filter_upwards with x
  unfold radialBound
  have hp : 0 < max ‖x‖ ε := hε.trans_le (le_max_right _ _)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hε (le_max_right _ _) (by linarith)) (by positivity)

private lemma radial_majorize {α ε : ℝ} (hα1 : α ≤ 1) {r : ℝ} (hr : 0 < r)
    {x : Source 2} (hx : x ≠ 0) :
    2 * (radialBound α ε x)^2 ≤ 8 * α^2 *
      ((ball (0 : Source 2) r).indicator (fun z => ‖z‖^(2*α-2)) x + r^(2*α-2)) := by
  have hx0 := norm_pos_iff.mpr hx
  have hm := Real.rpow_le_rpow_of_nonpos hx0 (le_max_left ‖x‖ ε) (show α-1 ≤ 0 by linarith)
  calc
    _ = 8 * α^2 * ((max ‖x‖ ε)^(α-1))^2 := by unfold radialBound; ring
    _ ≤ 8 * α^2 * (‖x‖^(α-1))^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (Real.rpow_nonneg (le_max_of_le_left hx0.le) _) hm _
    _ = 8 * α^2 * ‖x‖^(2*α-2) := by
      rw [← Real.rpow_mul_natCast hx0.le,show (α-1) * (↑(2:ℕ):ℝ) = 2*α-2 by push_cast; ring]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      by_cases h : x ∈ ball (0 : Source 2) r
      · rw [indicator_of_mem h]
        exact le_add_of_nonneg_right (by positivity)
      rw [indicator_of_notMem h,zero_add]
      rw [mem_ball,dist_zero_right,not_lt] at h
      exact Real.rpow_le_rpow_of_nonpos hr h (by linarith)

private lemma radial_kernel {α ε : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε)
    (y : Source 2) {r : ℝ} (hr : 0 < r) (hsub : ball y r ⊆ ball 0 1) :
    (∫ x in ball y r, 2 * (radialBound α ε x)^2) ≤
      16 * α * volume.real (ball (0 : Source 2) 1) * r^(2*α) := by
  have hf : Module.finrank ℝ (Source 2) = 2 := by simp [Source]
  have hs : -(Module.finrank ℝ (Source 2) : ℝ) < 2*α-2 := by
    rw [hf]; push_cast; linarith
  let F := fun z : Source 2 => ‖z‖^(2*α-2)
  have hi : IntegrableOn F (ball 0 r) volume := TauCeti.integrableOn_norm_rpow_ball hs
  have hi' : IntegrableOn ((ball 0 r).indicator F) (ball y r) volume :=
    (integrableOn_indicator_iff measurableSet_ball.nullMeasurableSet).mpr
      (hi.mono_set inter_subset_left)
  have hc : IntegrableOn (fun _ => r^(2*α-2)) (ball y r) volume :=
    integrableOn_const measure_ball_ne_top
  have hb := (radial_mem hα hα1 hε).integrable_sq.mono_measure (Measure.restrict_mono_set _ hsub)
  refine le_trans (integral_mono_ae (hb.const_mul 2)
    ((hi'.integrable.add hc.integrable).const_mul (8*α^2)) ?_) ?_
  ·
    have hzero : volume ({0} : Set (Source 2)) = 0 := measure_singleton 0
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hzero)] with x hx
    exact radial_majorize hα1 hr hx
  have hle : (∫ x in ball y r ∩ ball 0 r, F x) ≤ ∫ x in ball 0 r, F x :=
    setIntegral_mono_set hi (.of_forall fun x => Real.rpow_nonneg (norm_nonneg x) _)
      (Eventually.of_forall fun _ h => inter_subset_right h)
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hi' (integrableOn_const measure_ball_ne_top),
    setIntegral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,
    Measure.addHaar_real_ball_of_pos _ y hr,hf]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_left hle _) (by positivity))
  unfold F
  rw [TauCeti.integral_norm_rpow_ball hs hr.le,hf]
  push_cast
  rw [show (2:ℝ)+(2*α-2) = 2*α by ring,Real.rpow_sub hr (2*α) 2,Real.rpow_two]
  let V := volume.real (ball (0 : Source 2) 1)
  calc
    _ = (8 * α * V * r^(2*α)) * (1+α) := by unfold V; field_simp
    _ ≤ (8 * α * V * r^(2*α)) * 2 := by
      have hV : 0 ≤ V := measureReal_nonneg
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by unfold V; ring

private lemma radial_oscillation {α ε T : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hε : 0 < ε) (he : ε^α = 1/4) (ht : 0 ≤ T) (ht' : T < 1/4)
    {g : Source 2 → Sym ℝ 1} (hg : radialPower α ε =ᵐ[volume.restrict (ball 0 1)] g) :
    ¬ (∀ x ∈ ball 0 (3/4), ∀ y ∈ ball 0 (3/4),
      matchingDist (g x) (g y) ≤ T * dist x y ^ α) := by
  intro h
  have hh : HolderOnWith ⟨T,ht⟩ ⟨α,hα.le⟩ g (ball 0 (3/4)) := by
    intro x hx y hy
    erw [edist_dist,edist_dist,ENNReal.coe_nnreal_eq,NNReal.coe_mk,NNReal.coe_mk,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα.le,← ENNReal.ofReal_mul ht]
    exact ENNReal.ofReal_le_ofReal (h x hx y hy)
  have hl := lipschitzOnWith_univ.mp
    (radial_lip hα hα1 hε (s := univ) (fun _ _ => le_max_right _ _))
  have heq := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by norm_num : (3:ℝ)/4 ≤ 1)) hg)
    isOpen_ball hl.continuous.continuousOn (hh.continuousOn hα)
  let a : Source 2 := EuclideanSpace.single (0 : Fin 2) (1/2 : ℝ)
  have ha : ‖a‖ = 1/2 := by norm_num [a,EuclideanSpace.single]
  have ha' : a ∈ ball 0 (3/4) := by
    rw [mem_ball,dist_zero_right,ha]
    norm_num
  have hz : (0 : Source 2) ∈ ball 0 (3/4) := mem_ball_self (by norm_num)
  have hb := h a ha' 0 hz
  rw [← heq ha',← heq hz,radialPower,radialPower,matchingDist_one_replicate,
    dist_zero_right,ha,norm_zero,max_eq_right hε.le,he,Real.dist_eq] at hb
  have hi : (1:ℝ)/2 ≤ (max ((1:ℝ)/2) ε)^α := by
    calc
      _ = ((1:ℝ)/2)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ ((1:ℝ)/2)^α := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα1
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) (le_max_left _ _) hα.le
  have ht1 : T * ((1:ℝ)/2)^α ≤ T := mul_le_of_le_one_right ht
    (Real.rpow_le_one (by norm_num) (by norm_num) hα.le)
  linarith [(le_abs_self _).trans hb]

/-- The constant in Proposition 2.14 must depend on α. For fixed dimensions
m = 2, n = Q = 1 and δ = 3/4, every proposed uniform constant fails for
some Lipschitz map satisfying the growth estimate at all centers and radii. -/
theorem dls_proposition_2_14_uniform_counterexample (C : ℝ) (hC : 0 ≤ C) :
    ∃ α ∈ Ioc (0 : ℝ) 1, ∃ A : ℝ, 0 ≤ A ∧
      ∃ (f : Source 2 → Sym ℝ 1) (b : Fin 2 → Source 2 → ℝ),
        MemMetricSobolev (ball 0 1) 2 f ∧ IsLeastSobolevBound (ball 0 1) 2 f b ∧
        (∀ y ∈ ball (0 : Source 2) 1, ∀ r ∈ Ioo (0 : ℝ) (1-‖y‖),
          (∫ x in ball y r, ∑ j, (b j x)^2) ≤ A * r^(2*α)) ∧
        ∀ g : Source 2 → Sym ℝ 1, f =ᵐ[volume.restrict (ball 0 1)] g →
          ¬ (∀ x ∈ ball 0 (3/4), ∀ y ∈ ball 0 (3/4),
            matchingDist (g x) (g y) ≤ C * Real.sqrt A * dist x y ^ α) := by
  let A := fun α : ℝ => 16 * α * volume.real (ball (0 : Source 2) 1)
  have hc : Continuous (fun α => C * Real.sqrt (A α)) := by unfold A; fun_prop
  have ht : Tendsto (fun α => C * Real.sqrt (A α)) (𝓝[>] 0) (𝓝 0) := by
    simpa [A] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have he : ∀ᶠ α in 𝓝[>] (0 : ℝ), α ∈ Ioc (0 : ℝ) 1 ∧ C * Real.sqrt (A α) < 1/4 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
      with α hα h1 h
    exact ⟨⟨hα,le_of_lt h1⟩,h⟩
  obtain ⟨α,hα,hlt⟩ := he.exists
  let ε := ((1:ℝ)/4)^α⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have hpow : ε^α = 1/4 := Real.rpow_inv_rpow (by norm_num) hα.1.ne'
  have hl := lipschitzOnWith_univ.mp
    (radial_lip hα.1 hα.2 hε (s := univ) (fun _ _ => le_max_right _ _))
  have hf := (memMetricSobolev_of_lipschitz (ball 0 1) isOpen_ball isBounded_ball
    (u := radialPower α ε) (K := (α * ε^(α-1)).toNNReal) hl.dist_le_mul 2 (by norm_num)).1
  obtain ⟨b,hb⟩ := hf.exists_least_bound isOpen_ball isBounded_ball
  refine ⟨α,hα,A α,?_,_,b,hf,hb,?_,fun _ hg =>
    radial_oscillation hα.1 hα.2 hε hpow (by positivity) hlt hg⟩
  · exact mul_nonneg (mul_nonneg (by norm_num) hα.1.le) measureReal_nonneg
  intro y _ r hr
  have hsub : ball y r ⊆ ball 0 1 := by
    intro x hx
    apply mem_ball.mpr
    apply (dist_triangle x y 0).trans_lt
    rw [dist_zero_right]
    linarith [mem_ball.mp hx,hr.2]
  apply (hb.integral_le_local_lipschitz isBounded_ball hl (radial_mem hα.1 hα.2 hε)
    (.of_forall (radial_local hα.1 hα.2 hε)) hsub).trans
  push_cast
  exact radial_kernel hα.1 hα.2 hε y hr.1 hsub

end LeanGeometry.QValued
