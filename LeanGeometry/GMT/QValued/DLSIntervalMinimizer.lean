module

public import LeanGeometry.GMT.QValued.DLSIntervalLipschitz
public import LeanGeometry.GMT.QValued.DLSIntervalGeodesic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Dirichlet minimizers on an interval

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
Definitions 0.5–0.7, Theorems 0.8–0.9 and Proposition 3.5, in dimension one.

We take continuous representatives on the closed interval, with endpoint
values as traces. The energy uses the least majorant of the weak partials of
all distance probes. The interval representative theorem gives an integral
bound on every subinterval. Completing the square gives the sharp energy,
and equality forces constant speed. In particular the variational problem
can be solved without assuming that a minimizing map is Lipschitz.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter
attribute [local instance] matchingMetric

variable {E : Type*} [NormedAddCommGroup E] {Q : ℕ} {a b : ℝ}
  {f : ℝ → Sym E Q} {B : ℝ → ℝ}

/-- The continuous representative minimizes the energy of Definition 0.6
against every continuous Sobolev representative with the same two traces.
The majorants on both sides are the least ones from Definition 0.5. -/
@[expose] def IsIntervalDirMinimizing (a b : ℝ) (f : ℝ → Sym E Q) : Prop :=
  ContinuousOn f (Icc a b) ∧
  ∃ B : ℝ → ℝ, IsLeastIntervalSobolevBound a b 2 f B ∧
    ∀ g : ℝ → Sym E Q, ContinuousOn g (Icc a b) → g a = f a → g b = f b →
      ∀ C : ℝ → ℝ, IsLeastIntervalSobolevBound a b 2 g C →
        (∫ x in Icc a b, (B x)^2) ≤ ∫ x in Icc a b, (C x)^2

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsIntervalSobolevBound.dist_le_integral (hab : a < b)
    (hB : IsIntervalSobolevBound a b 2 f B) (hf : ContinuousOn f (Icc a b))
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    matchingDist (f x) (f y) ≤ ∫ t in Icc x y, B t := by
  obtain ⟨F,he,hF,_,hbound⟩ := hB.exists_representative hab (by norm_num)
  have heq := eqOn_Icc_of_continuousOn_ae_eq hab hf hF he
  rw [heq hx, heq hy, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hxy]
  exact hbound x hx y hy hxy

/-- Quantitative form of the lower bound. The L² deviation of any admissible
majorant from the chord speed is at most its excess energy. -/
theorem interval_energy_gap (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hB : IsIntervalSobolevBound a b 2 f B) :
    let K := matchingDist (f a) (f b) / (b-a)
    (∫ x in Icc a b, (B x - K)^2) ≤ (∫ x in Icc a b, (B x)^2) - (b-a)*K^2 := by
  let K := matchingDist (f a) (f b) / (b-a)
  have hK : 0 ≤ K := div_nonneg (show 0 ≤ dist (f a) (f b) from dist_nonneg) (sub_pos.mpr hab).le
  have hlen : K * (b-a) ≤ ∫ t in Icc a b, B t := by
    rw [show K * (b-a) = matchingDist (f a) (f b) from div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
    exact hB.dist_le_integral hab hf (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  have hexp (x : ℝ) : (B x - K)^2 = (B x)^2 - 2*K*B x + K^2 := by ring
  have hi := hB.1.integrable (by norm_num)
  have hi' := hi.const_mul (2*K)
  change (∫ x in Icc a b, (B x - K)^2) ≤ _ - (b-a)*K^2
  simp_rw [hexp]
  have hsub : Integrable (fun x => (B x)^2 - 2*K*B x) (volume.restrict (Icc a b)) :=
    hB.1.integrable_sq.sub hi'
  rw [integral_add hsub (integrable_const _),
    integral_sub hB.1.integrable_sq hi', integral_const_mul,
    setIntegral_const, Real.volume_real_Icc_of_le hab.le, smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hlen hK]

/-- Rigidity in the sharp interval energy estimate. -/
theorem interval_bound_eq_speed (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hB : IsIntervalSobolevBound a b 2 f B)
    (he : (∫ x in Icc a b, (B x)^2) ≤ (b-a)*(matchingDist (f a) (f b) / (b-a))^2) :
    B =ᵐ[volume.restrict (Icc a b)] fun _ => matchingDist (f a) (f b) / (b-a) := by
  let K := matchingDist (f a) (f b) / (b-a)
  have hz : (∫ x in Icc a b, (B x - K)^2) = 0 :=
    le_antisymm ((interval_energy_gap hab hf hB).trans (sub_nonpos.mpr he))
      (integral_nonneg fun _ => sq_nonneg _)
  have hi : Integrable (fun x => (B x - K)^2) (volume.restrict (Icc a b)) :=
    (hB.1.sub (memLp_const K)).integrable_sq
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp hz
  filter_upwards [hae] with x hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

private theorem least_interval_energy_le_const (hab : a < b) {K : ℝ}
    (hK : IsIntervalSobolevBound a b 2 f (fun _ => K)) :
    ∃ D, IsLeastIntervalSobolevBound a b 2 f D ∧
      (∫ x in Icc a b, (D x)^2) ≤ (b-a)*K^2 := by
  obtain ⟨_,_,_,_,_,hD⟩ := dls_interval_least_derivative hab (by norm_num) hK
  refine ⟨_,hD,?_⟩
  have hh := hD.2 _ hK
  apply le_trans _ (show (∫ _ in Icc a b, K^2) ≤ (b-a)*K^2 by
    rw [setIntegral_const, Real.volume_real_Icc_of_le hab.le, smul_eq_mul])
  apply integral_mono_ae hD.1.1.integrable_sq (integrable_const _)
  filter_upwards [hD.1.2.1, hh] with x hn hx using pow_le_pow_left₀ hn hx 2

private theorem minimizing_upper_bound (hab : a < b) (hmin : IsIntervalDirMinimizing a b f) :
    ∃ B, IsLeastIntervalSobolevBound a b 2 f B ∧
      B =ᵐ[volume.restrict (Icc a b)] fun _ => matchingDist (f a) (f b) / (b-a) := by
  let K := matchingDist (f a) (f b) / (b-a)
  have hK : 0 ≤ K := div_nonneg (show 0 ≤ dist (f a) (f b) from dist_nonneg) (sub_pos.mpr hab).le
  obtain ⟨g,ha,hb,hg⟩ := dls_interval_interpolation hab (f a) (f b)
  have hl : LipschitzOnWith ⟨K,hK⟩ g (Icc a b) :=
    LipschitzOnWith.of_dist_le_mul (fun x hx y hy => by rw [Real.dist_eq]; exact hg x hx y hy)
  obtain ⟨D,hD,he⟩ := least_interval_energy_le_const hab (interval_bound_of_dist_le hab hK g hg)
  obtain ⟨hf,B,hB,hm⟩ := hmin
  exact ⟨B,hB,interval_bound_eq_speed hab hf hB.1
    ((hm g hl.continuousOn ha hb D hD).trans he)⟩

/-- Exact energy and a.e. derivative for any minimizing representative. -/
theorem IsIntervalDirMinimizing.energy (hab : a < b) (hmin : IsIntervalDirMinimizing a b f)
    (hB : IsLeastIntervalSobolevBound a b 2 f B) :
    (B =ᵐ[volume.restrict (Icc a b)] fun _ => matchingDist (f a) (f b) / (b-a)) ∧
      (∫ x in Icc a b, (B x)^2) = matchingDist (f a) (f b)^2 / (b-a) := by
  obtain ⟨D,hD,he⟩ := minimizing_upper_bound hab hmin
  have hb := (hB.ae_eq hD).trans he
  refine ⟨hb,?_⟩
  have hsq : (fun x => (B x)^2) =ᵐ[volume.restrict (Icc a b)]
      (fun _ => (matchingDist (f a) (f b) / (b-a))^2) :=
    hb.fun_comp (fun z : ℝ => z^2)
  rw [integral_congr_ae hsq, setIntegral_const, Real.volume_real_Icc_of_le hab.le, smul_eq_mul]
  field_simp [(sub_pos.mpr hab).ne']

/-- The one-dimensional variational characterization, with no Lipschitz
assumption on the competitors. It includes the case of equal endpoint data. -/
theorem dls_interval_minimizing_iff (hab : a < b) (f : ℝ → Sym E Q) :
    IsIntervalDirMinimizing a b f ↔
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, matchingDist (f x) (f y) =
        matchingDist (f a) (f b) / (b-a) * |x-y| := by
  let K := matchingDist (f a) (f b) / (b-a)
  have hK : 0 ≤ K := div_nonneg (show 0 ≤ dist (f a) (f b) from dist_nonneg) (sub_pos.mpr hab).le
  constructor
  · intro hmin
    obtain ⟨B,hB,hbe⟩ := minimizing_upper_bound hab hmin
    apply dls_interval_distance_eq hab
    intro x hx y hy
    wlog hxy : x ≤ y generalizing x y
    · rw [matchingDist_comm, abs_sub_comm]
      exact this y hy x hx (le_of_not_ge hxy)
    apply (hB.1.dist_le_integral hab hmin.1 hx hy hxy).trans
    have he := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hx.1 hy.2) hbe
    rw [integral_congr_ae he, setIntegral_const, Real.volume_real_Icc_of_le hxy, smul_eq_mul,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy), mul_comm]
  intro hf
  have hle : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, matchingDist (f x) (f y) ≤ K * |x-y| :=
    fun x hx y hy => (hf x hx y hy).le
  have hl : LipschitzOnWith ⟨K,hK⟩ f (Icc a b) :=
    LipschitzOnWith.of_dist_le_mul (fun x hx y hy => by rw [Real.dist_eq]; exact hle x hx y hy)
  obtain ⟨D,hD,he⟩ := least_interval_energy_le_const hab (interval_bound_of_dist_le hab hK f hle)
  refine ⟨hl.continuousOn,D,hD,?_⟩
  intro g hg ha hb C hC
  apply he.trans
  have gap := interval_energy_gap hab hg hC.1
  rw [ha, hb] at gap
  exact sub_nonneg.mp ((integral_nonneg (fun _ => sq_nonneg _)).trans gap)

/-- DLS Theorem 0.8 on an interval. Both endpoint configurations are arbitrary. -/
theorem dls_interval_dirichlet_exists (hab : a < b) (A C : Sym E Q) :
    ∃ f : ℝ → Sym E Q, IsIntervalDirMinimizing a b f ∧ f a = A ∧ f b = C := by
  obtain ⟨f,ha,hb,hf⟩ := dls_interval_geodesic hab A C
  refine ⟨f,(dls_interval_minimizing_iff hab f).mpr ?_,ha,hb⟩
  rw [ha,hb]
  exact hf

end LeanGeometry.QValued
