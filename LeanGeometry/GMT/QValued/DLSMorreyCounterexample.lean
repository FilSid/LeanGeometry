module

public import LeanGeometry.GMT.QValued.Sobolev
import LeanGeometry.GMT.QValued.LipschitzSobolev
import LeanGeometry.GMT.QValued.HirschRetraction
import LeanGeometry.GMT.QValued.DLSBanachProbe
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # The centers of the balls in the Morrey estimate

Proposition 4.8 in De Lellis–Spadaro, *Q-valued functions revisited*
(arXiv:0803.0060v4), displays only concentric balls. Read literally, this
does not give (4.15). Take a cone of height one and slope k at a point of
norm 1/2. In dimension two the energy stays bounded as k grows, and it
vanishes on all balls of radius at most 1/4 centered at the origin.
Proposition 2.14 instead imposes growth at every center.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal Topology
attribute [local instance] matchingMetric

/-- The energy of a Lipschitz map on a subset is bounded by the dimension
times the integral of the square of a local Lipschitz bound. -/
theorem IsLeastSobolevBound.integral_le_local_lipschitz {m Q : ℕ} {E : Type*}
    [NormedAddCommGroup E] {Ω s : Set (Source m)} {K : ℝ≥0}
    {f : Source m → Sym E Q} {b : Fin m → Source m → ℝ}
    (hb : IsLeastSobolevBound Ω 2 f b) (hΩ : Bornology.IsBounded Ω)
    (hl : LipschitzWith K f) {w : Source m → ℝ} (hw : MemLp w 2 (volume.restrict Ω))
    (hlocal : ∀ᵐ x ∂volume.restrict Ω, ∃ L : ℝ≥0, (L : ℝ) ≤ w x ∧
      ∃ t ∈ 𝓝 x, LipschitzOnWith L f t) (hs : s ⊆ Ω) :
    (∫ x in s, ∑ j, (b j x)^2) ≤ ∫ x in s, (m : ℝ) * (w x)^2 := by
  apply integral_mono_ae
    ((integrable_finsetSum Finset.univ (fun j _ => (hb.1.1 j).1.integrable_sq)).mono_measure
      (Measure.restrict_mono_set _ hs))
    ((hw.integrable_sq.const_mul _).mono_measure (Measure.restrict_mono_set _ hs))
  apply ae_restrict_of_ae_restrict_of_subset hs
  filter_upwards [ae_all_iff.mpr (hb.le_local_lipschitz hΩ hl hw hlocal),
    ae_all_iff.mpr (fun j => (hb.1.1 j).2)] with x hx hpos
  calc
    _ ≤ ∑ _ : Fin m, (w x)^2 :=
      Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (hpos j) (hx j) _
    _ = _ := by simp

/-- A single-sheet cone of height one and slope k, truncated at zero. -/
@[expose] def dlsConeTent {m : ℕ} (a : Source m) (k : ℝ) (x : Source m) : Sym ℝ 1 :=
  Sym.replicate 1 (max (1 - k * dist x a) 0)

theorem dlsConeTent_lipschitz {m : ℕ} (a : Source m) {k : ℝ} (hk : 0 < k) :
    LipschitzWith k.toNNReal (dlsConeTent a k) := by
  have h : LipschitzWith k.toNNReal (fun x => k * dist x a) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.coe_toNNReal k hk.le, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hk]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le x y a) hk.le
  have h' := ((LipschitzWith.const (1 : ℝ)).sub h).max (LipschitzWith.const 0)
  rw [zero_add,max_eq_left (show 0 ≤ k.toNNReal from bot_le)] at h'
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change matchingDist _ _ ≤ _
  rw [dlsConeTent,dlsConeTent,matchingDist_one_replicate]
  exact h'.dist_le_mul x y

theorem dlsConeTent_local {m : ℕ} (a : Source m) {k : ℝ} (hk : 0 < k) (x : Source m) :
    ∃ L : ℝ≥0, (L : ℝ) ≤ (ball a (2/k)).indicator (fun _ => k) x ∧
      ∃ t ∈ 𝓝 x, LipschitzOnWith L (dlsConeTent a k) t := by
  by_cases hx : x ∈ ball a (2/k)
  · rw [indicator_of_mem hx]
    exact ⟨k.toNNReal,(Real.coe_toNNReal k hk.le).le,univ,univ_mem,
      (dlsConeTent_lipschitz a hk).lipschitzOnWith⟩
  rw [indicator_of_notMem hx]
  have hx' : 1/k < dist x a :=
    (div_lt_div_of_pos_right (by norm_num : (1:ℝ) < 2) hk).trans_le
      (le_of_not_gt (fun h => hx (mem_ball.mpr h)))
  let t := {y | 1/k < dist y a}
  have ht : t ∈ 𝓝 x :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hx'
  have hzero (y : Source m) (hy : y ∈ t) : dlsConeTent a k y = Sym.replicate 1 (0 : ℝ) := by
    have hy' := (div_lt_iff₀ hk).mp (show 1/k < dist y a from hy)
    rw [dlsConeTent,max_eq_right (by linarith)]
  refine ⟨0,le_rfl,t,ht,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro y hy z hz
  simp [hzero y hy,hzero z hz]

private lemma tent_energy {a : Source 2} (ha : ‖a‖ = 1/2)
    {k : ℝ} (hk : 8 < k) {b : Fin 2 → Source 2 → ℝ}
    (hb : IsLeastSobolevBound (ball 0 1) 2 (dlsConeTent a k) b)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    (∫ x in ball 0 r, ∑ j, (b j x)^2) ≤
      128 * volume.real (ball (0 : Source 2) 1) * r^2 := by
  have hk0 : 0 < k := by linarith
  let : IsFiniteMeasure (volume.restrict (ball (0 : Source 2) 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have h := hb.integral_le_local_lipschitz isBounded_ball (dlsConeTent_lipschitz a hk0)
    ((memLp_const k).indicator measurableSet_ball.nullMeasurableSet)
    (.of_forall (dlsConeTent_local a hk0)) (ball_subset_ball hr.2)
  apply h.trans
  have heq : (fun x => (↑(2 : ℕ) : ℝ) * ((ball a (2/k)).indicator (fun _ => k) x)^2) =
      (ball a (2/k)).indicator (fun _ => 2*k^2) := by
    ext x
    by_cases hx : x ∈ ball a (2/k) <;> simp [hx]
  rw [heq,setIntegral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul]
  by_cases hr' : r ≤ 1/4
  · have hempty : ball 0 r ∩ ball a (2/k) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro x ⟨hx,hy⟩
      have hi := dist_triangle a x 0
      rw [dist_zero_right,ha,dist_comm a x] at hi
      have hu : 2/k < 1/4 := (div_lt_iff₀ hk0).mpr (by linarith)
      linarith [mem_ball.mp hx,mem_ball.mp hy]
    rw [hempty,measureReal_empty,zero_mul]
    positivity
  have h2 : 0 < 2/k := by positivity
  have hf : Module.finrank ℝ (Source 2) = 2 := by simp [Source]
  calc
    _ ≤ volume.real (ball a (2/k)) * (2*k^2) :=
      mul_le_mul_of_nonneg_right (measureReal_mono inter_subset_right) (by positivity)
    _ = 8 * volume.real (ball (0 : Source 2) 1) := by
      rw [Measure.addHaar_real_ball_of_pos _ a h2,hf]
      field_simp
      ring
    _ ≤ _ := by
      rw [mul_right_comm (128 : ℝ)]
      exact mul_le_mul_of_nonneg_right (by nlinarith [not_le.mp hr']) measureReal_nonneg

/-- The displayed concentric-ball hypothesis of Proposition 4.8 is insufficient
even for m = 2, n = Q = 1, α = 1, δ = 3/4. The energy estimate holds for every
radius, while the proposed Lipschitz bound fails for every a.e. representative. -/
theorem dls_proposition_4_8_concentric_counterexample :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ C : ℝ, 0 ≤ C →
      ∃ (f : Source 2 → Sym ℝ 1) (b : Fin 2 → Source 2 → ℝ),
        MemMetricSobolev (ball 0 1) 2 f ∧ IsLeastSobolevBound (ball 0 1) 2 f b ∧
        (∀ r ∈ Ioc (0 : ℝ) 1, (∫ x in ball 0 r, ∑ j, (b j x)^2) ≤ A * r^2) ∧
        ∀ g : Source 2 → Sym ℝ 1, f =ᵐ[volume.restrict (ball 0 1)] g →
          ¬ (∀ x ∈ ball 0 (3/4), ∀ y ∈ ball 0 (3/4),
            matchingDist (g x) (g y) ≤ C * Real.sqrt A * dist x y) := by
  let A := 128 * volume.real (ball (0 : Source 2) 1)
  refine ⟨A,by unfold A; positivity,?_⟩
  intro C hC
  obtain ⟨k,hk⟩ := exists_gt (max 8 (C * Real.sqrt A))
  obtain ⟨h8,hk'⟩ := max_lt_iff.mp hk
  have hk0 : 0 < k := by linarith
  let a : Source 2 := EuclideanSpace.single (0 : Fin 2) (1/2 : ℝ)
  have ha : ‖a‖ = 1/2 := by norm_num [a,EuclideanSpace.single]
  have hl := dlsConeTent_lipschitz a hk0
  have hf := (memMetricSobolev_of_lipschitz (ball 0 1) isOpen_ball isBounded_ball
    (u := dlsConeTent a k) (K := k.toNNReal) hl.dist_le_mul 2 (by norm_num)).1
  obtain ⟨b,hb⟩ := hf.exists_least_bound isOpen_ball isBounded_ball
  refine ⟨_,b,hf,hb,fun _ hr => tent_energy ha h8 hb hr,?_⟩
  intro g heg hg
  have hg' : LipschitzOnWith (C * Real.sqrt A).toNNReal g (ball 0 (3/4)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.coe_toNNReal _ (by positivity)]
    exact hg x hx y hy
  have he := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by norm_num : (3:ℝ)/4 ≤ 1)) heg)
    isOpen_ball hl.continuous.continuousOn hg'.continuousOn
  let z : Source 2 := EuclideanSpace.single (0 : Fin 2) (1/2 + 1/k : ℝ)
  have hd : dist z a = 1/k := by
    simp [z,a,EuclideanSpace.single,abs_of_pos hk0]
  have ha' : a ∈ ball 0 (3/4) := by
    rw [mem_ball,dist_zero_right,ha]
    norm_num
  have hz : z ∈ ball 0 (3/4) := by
    apply mem_ball.mpr
    apply (dist_triangle z a 0).trans_lt
    rw [dist_zero_right,ha,hd]
    linarith [(div_lt_iff₀ hk0).mpr (show (1:ℝ) < 1/4 * k by linarith)]
  have h := hg z hz a ha'
  rw [← he hz,← he ha',dlsConeTent,dlsConeTent,matchingDist_one_replicate,hd,
    mul_one_div_cancel hk0.ne',dist_self,Real.dist_eq] at h
  norm_num at h
  rw [← div_eq_mul_inv] at h
  exact hk'.not_ge (by simpa using (le_div_iff₀ hk0).mp h)

end LeanGeometry.QValued
