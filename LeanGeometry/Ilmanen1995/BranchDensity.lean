module

public import LeanGeometry.Ilmanen1995.FilledBranchOrder
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.NormRpow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Branch multiplicity from a counted area limit

Use comparison disks of radius r with target radii (c ± δ) r^(n+1).
These comparisons only use the local mass formula in a single chart.
-/

namespace LeanGeometry.Ilmanen1995

open Asymptotics Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace

private theorem model_disk_integral (n : ℕ) (d : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ z in ball (0 : ℂ) r, (d * ‖z‖ ^ n) ^ 2 =
      d ^ 2 * Real.pi / ((n : ℝ) + 1) * (r ^ (n + 1)) ^ 2 := by
  have h := TauCeti.integral_norm_rpow_ball (E := ℂ) (mu := volume) (s := ↑(n * 2 : ℕ))
    (by rw [Complex.finrank_real_complex]; push_cast; linarith [(Nat.cast_nonneg (α := ℝ) n)]) hr.le
  have hvol : volume.real (ball (0 : ℂ) 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  rw [Complex.finrank_real_complex, hvol,
    show ((2 : ℕ) : ℝ) + ↑(n * 2 : ℕ) = ↑((n + 1) * 2 : ℕ) by push_cast; ring] at h
  simp only [Real.rpow_natCast, pow_mul] at h
  simp only [mul_pow, integral_const_mul, h]
  push_cast
  field_simp

private theorem bound_first_term {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℂ → F} {n : ℕ} {c δ : ℝ} (h : HasFirstTerm G n) (hs : ContDiffAt ℝ ∞ G 0)
    (hn : ∀ z, ‖originTerm G n z‖ = c * ‖z‖ ^ n) (hδ : 0 < δ) :
    ∀ᶠ z in 𝓝 (0 : ℂ), (c - δ) * ‖z‖ ^ n ≤ ‖G z‖ ∧ ‖G z‖ ≤ (c + δ) * ‖z‖ ^ n := by
  have ho := (h.taylor_remainder hs).trans_isLittleO
    (isLittleO_norm_pow_norm_pow n.lt_succ_self)
  filter_upwards [ho.def hδ] with z hz
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] at hz
  have hb := (abs_norm_sub_norm_le (G z) (originTerm G n z)).trans hz
  rw [hn, abs_le] at hb
  constructor <;> linarith

private theorem tendsto_radius {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Tendsto (fun r : ℝ ↦ a * r ^ (n + 1)) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have ht : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := a)).mul (ht.pow (n + 1))
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_pos ha (pow_pos (show 0 < r from hr) _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : ℂ → E} {n : ℕ} {c κ : ℝ} {m : ℝ → ℝ}

private theorem eventually_scaled {a : ℝ} (ha : 0 < a) (n : ℕ) {P : ℝ → Prop}
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), P (m (a * r ^ (n + 1)) / (Real.pi * (r ^ (n + 1)) ^ 2))) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), P (m s / (Real.pi * s ^ 2) * a ^ 2) := by
  obtain ⟨r,hr,hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsGT (show 0 < a * r^(n+1) from mul_pos ha (pow_pos hr _))] with s hs
  let u := (s / a) ^ ((↑(n+1 : ℕ) : ℝ)⁻¹)
  have hs' : 0 < s := hs.1
  have hu : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  have heu : u ^ (n + 1) = s / a := Real.rpow_inv_natCast_pow (by positivity) (by simp)
  have hur : u < r := by
    by_contra! hru
    exact hs.2.not_ge ((le_div_iff₀' ha).mp (heu ▸ pow_le_pow_left₀ hr.le hru (n+1)))
  have he : P (m (a * u ^ (n + 1)) / (Real.pi * (u ^ (n + 1)) ^ 2)) := hr' ⟨hu,hur⟩
  rw [heu, mul_div_cancel₀ _ ha.ne'] at he
  convert he using 1
  field_simp

private theorem HasRadialFirstTerm.mass_inequalities (h : HasRadialFirstTerm G n c)
    (hm : ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ),
      m s = ∫ z in {z ∈ ball (0:ℂ) R | ‖G z‖ < s}, ‖fderiv ℝ G z‖ ^ 2)
    {δ : ℝ} (hδ : 0 < δ) (hδc : δ < c) (hδd : δ < ((n : ℝ) + 1) * c) :
    (∀ᶠ s in 𝓝[>] (0:ℝ), (((n : ℝ) + 1) * c - δ) ^ 2 / ((n : ℝ) + 1) ≤
      m s / (Real.pi * s ^ 2) * (c + δ) ^ 2) ∧
    (∀ᶠ s in 𝓝[>] (0:ℝ), m s / (Real.pi * s ^ 2) * (c - δ) ^ 2 ≤ (((n : ℝ) + 1) * c + δ) ^ 2 / ((n : ℝ) + 1)) := by
  let d := ((n : ℝ) + 1) * c
  have hδ' : 0 < d - δ := sub_pos.mpr hδd
  have hc := h.pos
  have hp : 0 < c + δ := by positivity
  have hq : 0 < c - δ := sub_pos.mpr hδc
  have hG := bound_first_term h.first h.smooth h.radial hδ
  have hD := bound_first_term (h.first.derivative h.smooth)
    (h.smooth.fderiv_right (by simp)) h.speed hδ
  have hs := (h.smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  obtain ⟨R₀,hR₀,hb⟩ := nhds_basis_closedBall.eventually_iff.mp (hG.and (hD.and hs))
  have hpos : ∀ᶠ R in 𝓝[>] (0:ℝ), 0 < R := self_mem_nhdsWithin
  have hlt (a : ℝ) (ha : 0 < a) : ∀ᶠ R in 𝓝[>] (0:ℝ), R < a :=
    (eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds
  obtain ⟨R,hR,hRR,hMR⟩ := (hpos.and ((hlt _ hR₀).and hm)).exists
  have bound := fun z (hz : z ∈ closedBall (0:ℂ) R) ↦ hb (closedBall_subset_closedBall
    (le_of_lt (show R < R₀ from hRR)) hz)
  have hi : IntegrableOn (fun z ↦ ‖fderiv ℝ G z‖ ^ 2) (ball 0 R) := by
    have ht : ContinuousOn (fun z ↦ ‖fderiv ℝ G z‖ ^ 2) (closedBall 0 R) :=
      fun z hz ↦ (((bound z hz).2.2.continuousAt_fderiv one_ne_zero).norm.pow 2).continuousWithinAt
    exact (ht.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have him (a r : ℝ) : IntegrableOn (fun z : ℂ ↦ (a * ‖z‖ ^ n) ^ 2) (ball 0 r) :=
    (ContinuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall (0 : ℂ) r)
      (show ContinuousOn (fun z : ℂ ↦ (a * ‖z‖ ^ n) ^ 2) _ from
        (continuous_const.mul (continuous_norm.pow n) |>.pow 2).continuousOn)).mono_set
      ball_subset_closedBall
  constructor
  · apply eventually_scaled (m := m) hp n (P := fun z ↦ (d-δ)^2 / ((n:ℝ)+1) ≤ z)
    filter_upwards [hpos, hlt _ hR,
      (tendsto_radius hp n).eventually hMR] with r hr hrR hmr
    have hr' : 0 < r := hr
    have hsub : ball (0:ℂ) r ⊆ ball 0 R := ball_subset_ball (le_of_lt hrR)
    rw [hmr, le_div_iff₀ (by positivity), ← mul_assoc, div_mul_eq_mul_div,
      ← model_disk_integral n (d - δ) hr']
    refine (setIntegral_mono_on (him _ _) (hi.mono_set hsub) measurableSet_ball ?_).trans
      (setIntegral_mono_set (hi.mono_set (fun _ hz ↦ hz.1))
        (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall ?_))
    · intro z hz
      exact pow_le_pow_left₀ (by positivity) (bound z (ball_subset_closedBall (hsub hz))).2.1.1 _
    · intro z hz
      have hzr := hsub hz
      refine ⟨hzr, (bound z (ball_subset_closedBall hzr)).1.2.trans_lt ?_⟩
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (mem_ball_zero_iff.mp hz)
        (norm_nonneg _) (Nat.succ_ne_zero n)) hp
  · apply eventually_scaled (m := m) hq n (P := fun z ↦ z ≤ (d+δ)^2 / ((n:ℝ)+1))
    filter_upwards [hpos, hlt _ hR,
      (tendsto_radius hq n).eventually hMR] with r hr hrR hmr
    have hr' : 0 < r := hr
    have hsub : ball (0:ℂ) r ⊆ ball 0 R := ball_subset_ball (le_of_lt hrR)
    rw [hmr, div_le_iff₀ (by positivity), ← mul_assoc, div_mul_eq_mul_div,
      ← model_disk_integral n (d + δ) hr']
    refine (setIntegral_mono_set (hi.mono_set hsub) (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall ?_)).trans
      (setIntegral_mono_on (hi.mono_set hsub) (him _ _) measurableSet_ball ?_)
    · intro z hz
      apply mem_ball_zero_iff.mpr
      by_contra! hrz
      exact (not_le_of_gt hz.2) ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr'.le hrz _)
        hq.le).trans (bound z (ball_subset_closedBall hz.1)).1.1)
    · intro z hz
      exact pow_le_pow_left₀ (norm_nonneg _) (bound z (ball_subset_closedBall (hsub hz))).2.1.2 _


/-- The local counted chart integral has a density at the centre. -/
public theorem HasRadialFirstTerm.tendsto_density (h : HasRadialFirstTerm G n c)
    (hm : ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ),
      m s = ∫ z in {z ∈ ball (0:ℂ) R | ‖G z‖ < s}, ‖fderiv ℝ G z‖ ^ 2) :
    Tendsto (fun s ↦ m s / (Real.pi * s ^ 2)) (𝓝[>] 0) (𝓝 ((n : ℝ) + 1)) := by
  let d := ((n : ℝ) + 1) * c
  have hc := h.pos
  have hd : 0 < d := by unfold d; positivity
  have he : d^2 / ((n:ℝ)+1) = ((n:ℝ)+1) * c^2 := by unfold d; field_simp
  have hpos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < min c d := Ioo_mem_nhdsGT (lt_min hc hd)
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    have hlt : ∀ᶠ δ in 𝓝 (0:ℝ), b * (c+δ)^2 < (d-δ)^2 / ((n:ℝ)+1) := by
      apply ContinuousAt.eventually_lt
        (f := fun δ : ℝ ↦ b * (c+δ)^2) (g := fun δ : ℝ ↦ (d-δ)^2 / ((n:ℝ)+1))
        (by fun_prop) (by fun_prop)
      simp only [add_zero,sub_zero,he]
      exact mul_lt_mul_of_pos_right hb (by positivity)
    obtain ⟨δ,⟨hδ,hδ'⟩,hb'⟩ := (hpos.and (hlt.filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨hδc,hδd⟩ := lt_min_iff.mp hδ'
    filter_upwards [(h.mass_inequalities hm hδ hδc hδd).1] with s hs
    exact lt_of_mul_lt_mul_right (hb'.trans_le hs) (sq_nonneg _)
  · intro b hb
    have hlt : ∀ᶠ δ in 𝓝 (0:ℝ), (d+δ)^2 / ((n:ℝ)+1) < b * (c-δ)^2 := by
      apply ContinuousAt.eventually_lt
        (f := fun δ : ℝ ↦ (d+δ)^2 / ((n:ℝ)+1)) (g := fun δ : ℝ ↦ b * (c-δ)^2)
        (by fun_prop) (by fun_prop)
      simp only [add_zero,sub_zero,he]
      exact mul_lt_mul_of_pos_right hb (by positivity)
    obtain ⟨δ,⟨hδ,hδ'⟩,hb'⟩ := (hpos.and (hlt.filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨hδc,hδd⟩ := lt_min_iff.mp hδ'
    filter_upwards [(h.mass_inequalities hm hδ hδc hδd).2] with s hs
    exact lt_of_mul_lt_mul_right (hs.trans_lt hb') (sq_nonneg _)

/-- For a counted area in a centred conformal chart, every limiting area
ratio equals the degree of the first nonzero Taylor term of the map. -/
public theorem HasRadialFirstTerm.density_eq_degree (h : HasRadialFirstTerm G n c)
    (hm : ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ),
      m s = ∫ z in {z ∈ ball (0:ℂ) R | ‖G z‖ < s}, ‖fderiv ℝ G z‖ ^ 2)
    (hκ : Tendsto (fun s ↦ m s / (Real.pi * s ^ 2)) (𝓝[>] 0) (𝓝 κ)) :
    κ = (n : ℝ) + 1 := by
  exact tendsto_nhds_unique hκ (h.tendsto_density hm)

/-- If an integer density was computed by a different method, this recovers
the Taylor degree on the very same branch. -/
public theorem HasRadialFirstTerm.degree_eq_of_density (h : HasRadialFirstTerm G n c)
    (hm : ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ),
      m s = ∫ z in {z ∈ ball (0:ℂ) R | ‖G z‖ < s}, ‖fderiv ℝ G z‖ ^ 2)
    {k : ℕ} (hk : Tendsto (fun s ↦ m s / (Real.pi * s ^ 2)) (𝓝[>] 0) (𝓝 (k : ℝ))) :
    n + 1 = k := by
  exact_mod_cast (h.density_eq_degree hm hk).symm


/-- Away from the origin the first term guarantees an immersion, and also
excludes any second preimage of the centre, on every sufficiently small disk. -/
public theorem HasRadialFirstTerm.eventually_chart_regular (h : HasRadialFirstTerm G n c) :
    ∀ᶠ R in 𝓝[>] (0:ℝ), ContDiffOn ℝ 1 G (ball 0 R) ∧
      ∀ z ∈ ball (0:ℂ) R \ {0}, G z ≠ 0 ∧ Injective (fderiv ℝ G z) ∧
        ‖fderiv ℝ G z 1‖ = ‖fderiv ℝ G z Complex.I‖ ∧
        ⟪fderiv ℝ G z 1, fderiv ℝ G z Complex.I⟫_ℝ = 0 := by
  have hc := h.pos
  have hd : 0 < ((n : ℝ) + 1) * c := by positivity
  have hG := bound_first_term h.first h.smooth h.radial (half_pos hc)
  have hD := bound_first_term (h.first.derivative h.smooth)
    (h.smooth.fderiv_right (by simp)) h.speed (half_pos hd)
  have hs := (h.smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  obtain ⟨R₀,hR₀,hb⟩ := nhds_basis_ball.eventually_iff.mp
    (hG.and (hD.and (hs.and h.conformal)))
  filter_upwards [(eventually_lt_nhds hR₀).filter_mono nhdsWithin_le_nhds] with R hR
  have hsub : ball (0:ℂ) R ⊆ ball 0 R₀ := ball_subset_ball hR.le
  refine ⟨fun z hz ↦ (hb (hsub hz)).2.2.1.contDiffWithinAt, ?_⟩
  intro z hz
  obtain ⟨hg,hdz,_,hn,ho⟩ := hb (hsub hz.1)
  have hz' := norm_pos_iff.mpr (show z ≠ 0 from hz.2)
  have hnorm : 0 < ‖fderiv ℝ G z‖ :=
    (mul_pos (sub_pos.mpr (half_lt_self hd)) (pow_pos hz' _)).trans_le hdz.1
  refine ⟨norm_pos_iff.mp ((mul_pos (sub_pos.mpr (half_lt_self hc))
    (pow_pos hz' _)).trans_le hg.1), ?_, hn, ho⟩
  intro a b hab
  have hl := (clm_norm_orthogonal hn ho (a - b)).1
  rw [map_sub,hab,sub_self,norm_zero] at hl
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hl.symm).resolve_left hnorm.ne'))

end LeanGeometry.Ilmanen1995
