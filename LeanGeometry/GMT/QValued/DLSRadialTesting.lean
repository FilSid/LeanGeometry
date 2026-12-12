module

public import LeanGeometry.GMT.QValued.DLSBallGrowth
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Recovering boundary identities from radial test functions

For DLS Proposition 3.2, take as radial profile the tail primitive of
an arbitrary smooth test on the interval of radii. Fubini gives the
ball term and polar coordinates give the surface term.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff
variable {m : ℕ} {x : Source m} {R : ℝ} {e k : Source m → ℝ}
  {ψ : ℝ → ℝ}

private theorem tail_profile (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ Ioo 0 R) :
    let φ := fun t => ∫ s in t..R, ψ s
    ContDiff ℝ ∞ φ ∧ (∀ t, deriv φ t = -ψ t) ∧
      (∀ᶠ t in 𝓝 (0:ℝ), φ t = φ 0) ∧ (∀ t, R ≤ t → φ t = 0) := by
  intro φ
  have hc := hψ.continuous
  have hd (t : ℝ) : HasDerivAt φ (-ψ t) t :=
    intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable t R)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  refine ⟨contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, ?_⟩,
    fun t => (hd t).deriv, ?_, ?_⟩
  · rw [show deriv φ = -ψ from funext fun t => (hd t).deriv]
    exact hψ.neg
  · have hz : ψ =ᶠ[𝓝 (0:ℝ)] 0 := notMem_tsupport_iff_eventuallyEq.mp
      (fun h => (lt_irrefl _) (hs h).1)
    obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp hz
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with t ht
    have he : EqOn ψ (fun _ => 0) (uIcc t 0) := fun _ hu =>
      h ((convex_ball (0:ℝ) δ).ordConnected.uIcc_subset ht (mem_ball_self hδ) hu)
    dsimp only [φ]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable t 0)
      (hc.intervalIntegrable 0 R), intervalIntegral.integral_congr he,
      intervalIntegral.integral_zero,zero_add]
  · intro t ht
    have he : EqOn ψ (fun _ => 0) (uIcc t R) := by
      rw [uIcc_comm,uIcc_of_le ht]
      exact fun _ hu => image_eq_zero_of_notMem_tsupport (fun h => hu.1.not_gt (hs h).2)
    exact (intervalIntegral.integral_congr he).trans intervalIntegral.integral_zero

private theorem integral_tail_profile (he : IntegrableOn e (ball x R))
    (hc : Continuous ψ) :
    (∫ y in ball x R, e y * ∫ t in dist y x..R, ψ t) =
      ∫ t in Ioo 0 R, ψ t * ∫ y in ball x t, e y := by
  let A := {z : Source m × ℝ | dist z.1 x < z.2}
  let F (y : Source m) (t : ℝ) := A.indicator (fun z => e z.1 * ψ z.2) (y,t)
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (ball x R)).prod (volume.restrict (Ioo 0 R))) :=
    (Integrable.mul_prod he (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).indicator
      (measurableSet_lt (by fun_prop) measurable_snd)
  refine Eq.trans ?_ ((integral_integral_swap hi).trans ?_)
  · apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    have heq : F y = (Ioi (dist y x)).indicator (fun t => e y * ψ t) := by
      ext t
      by_cases h : dist y x < t <;> simp [F,A,indicator,h]
    have hset : Ioo 0 R ∩ Ioi (dist y x) = Ioo (dist y x) R :=
      Set.ext fun _ => ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨dist_nonneg.trans_lt h.1,h.2⟩,h.1⟩⟩
    dsimp only
    rw [heq,setIntegral_indicator measurableSet_Ioi,hset,
      intervalIntegral.integral_of_le (mem_ball.mp hy).le,setIntegral_congr_set Ioo_ae_eq_Ioc,
      integral_const_mul]
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have heq : (fun y => F y t) = (ball x t).indicator (fun y => e y * ψ t) := by
      ext y
      by_cases h : dist y x < t <;> simp [F,A,indicator,mem_ball,h]
    dsimp only
    rw [heq,setIntegral_indicator measurableSet_ball,
      inter_eq_right.mpr (ball_subset_ball ht.2.le),integral_mul_const,mul_comm]

variable [NeZero m]

private theorem integral_radial_pairing (hk : IntegrableOn k (ball x R))
    (hc : Continuous ψ) (hs : HasCompactSupport ψ) :
    (∫ y in ball x R, ψ (dist y x) * k y) =
      ∫ t in Ioo 0 R, ψ t * dlsSurfaceIntegral x t k := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hc
  have hi : IntegrableOn (fun y => ψ (dist y x) * k y) (ball x R) :=
    Integrable.bdd_mul hk (by fun_prop) (Eventually.of_forall fun y => hC (dist y x))
  rw [dls_integral_ball_spheres hi]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only [dlsSurfaceIntegral]
  simp_rw [dls_dist_polar x ht.1.le,integral_const_mul]
  ring

/-- A weak identity against radial cutoffs gives the boundary identity
for almost every radius. Neither the bulk nor the flux density needs
to be continuous. -/
theorem dls_radial_testing {U : Set (Source m)} (hU : MeasurableSet U)
    (hR : 0 < R) (hx : ball x R ⊆ U) (he : IntegrableOn e (ball x R))
    (hk : IntegrableOn k (ball x R))
    (htest : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∀ᶠ t in 𝓝 (0:ℝ), φ t = φ 0) →
      (∀ t, R ≤ t → φ t = 0) →
      (∫ y in U, e y * φ (dist y x) + deriv φ (dist y x) * k y) = 0) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), (∫ y in ball x r, e y) = dlsSurfaceIntegral x r k := by
  have hb : IntegrableOn (fun t => ∫ y in ball x t, e y) (Ioo 0 R) := by
    have h := (dls_ball_integral_ac hR.le he).1.continuousOn
    rw [uIcc_of_le hR.le] at h
    exact h.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hs := (dls_integrable_spheres hk).2
  suffices h : ∀ᵐ r, r ∈ Ioo 0 R →
      (∫ y in ball x r, e y) - dlsSurfaceIntegral x r k = 0 by
    exact (ae_restrict_iff' measurableSet_Ioo).mpr
      (h.mono fun _ ht hr => sub_eq_zero.mp (ht hr))
  refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hb.sub hs).locallyIntegrableOn ?_
  intro ψ hψ hsψ hu
  let φ := fun t => ∫ s in t..R, ψ s
  obtain ⟨hc,hd,h0,h1⟩ := tail_profile hψ hu
  have h := htest φ hc h0 h1
  have hvan (y : Source m) (hy : y ∈ U \ ball x R) :
      e y * φ (dist y x) + deriv φ (dist y x) * k y = 0 := by
    have ht := not_lt.mp (mt mem_ball.mpr hy.2)
    have hz := image_eq_zero_of_notMem_tsupport
      (show dist y x ∉ tsupport ψ from fun hp => ht.not_gt (hu hp).2)
    simp only [φ, h1 _ ht,hd,hz,neg_zero,zero_mul,mul_zero,zero_add]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU hx hvan] at h
  obtain ⟨C,hC⟩ := hsψ.exists_bound_of_continuous hψ.continuous
  have hi : IntegrableOn (fun y => ψ (dist y x) * k y) (ball x R) :=
    Integrable.bdd_mul hk (by fun_prop) (Eventually.of_forall fun y => hC (dist y x))
  have hj : IntegrableOn (fun y => e y * φ (dist y x)) (ball x R) := by
    have hc' : Continuous φ := hc.continuous
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hc'.continuousOn : ContinuousOn φ (Icc 0 R))
    exact Integrable.mul_bdd he (by fun_prop)
      ((ae_restrict_mem measurableSet_ball).mono fun y hy =>
        hB _ ⟨dist_nonneg,(mem_ball.mp hy).le⟩)
  dsimp only [φ] at h
  simp_rw [hd,neg_mul,← sub_eq_add_neg] at h
  rw [integral_sub hj hi,integral_tail_profile he hψ.continuous,
    integral_radial_pairing hk hψ.continuous hsψ] at h
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 R)
    (fun t ht => by rw [image_eq_zero_of_notMem_tsupport (mt (@hu t) ht),zero_smul])]
  simp only [smul_eq_mul,mul_sub]
  rw [integral_sub (Integrable.bdd_mul hb hψ.continuous.aestronglyMeasurable
    (Eventually.of_forall hC)) (Integrable.bdd_mul hs hψ.continuous.aestronglyMeasurable
    (Eventually.of_forall hC))]
  exact h

end LeanGeometry.QValued
