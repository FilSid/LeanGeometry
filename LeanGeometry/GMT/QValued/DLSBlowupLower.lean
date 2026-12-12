module

public import LeanGeometry.GMT.QValued.DLSBlowupScale
public import LeanGeometry.GMT.QValued.DLSFrequencyGrowth
public import LeanGeometry.GMT.QValued.DLSEnergyDecayHolder
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # A lower frequency bound from radial energy decay at a zero -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {U : Opens (Source m)} {x c y : Source m} {r k s R : ℝ}
local notation "X" => Source m
local notation "μU" => volume.restrict (U : Set (Source m))

variable {α β : ℝ}
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)

/-- Angular integral of the squared norm, with its value at radius zero. -/
@[expose] def dlsSphereMeanSq (f : X → Sym (Source n) Q) (x : X) (s : ℝ) : ℝ :=
  ∫ θ : S, matchingDist (f (x + s • (θ:X))) (Sym.replicate Q 0) ^ 2 ∂σ

theorem dlsSphereMeanSq_continuous (hc : ContinuousOn f (closedBall x r)) :
    ContinuousOn (dlsSphereMeanSq f x) (Icc 0 r) := by
  let u (y : X) := matchingDist (f y) (Sym.replicate Q 0) ^ 2
  have hu : ContinuousOn u (closedBall x r) :=
    (continuous_dist.comp_continuousOn (hc.prodMk (continuousOn_const
      (c := Sym.replicate Q (0 : Source n))))).pow 2
  obtain ⟨C,hC⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hu
  have hmem (s : ℝ) (hs : s ∈ Icc 0 r) (θ : S) : x + s • (θ:X) ∈ closedBall x r :=
    mem_closedBall.mpr ((dls_dist_polar x hs.1 θ).trans_le hs.2)
  apply continuousOn_of_dominated (bound := fun _ => C)
  · intro t ht
    exact (hu.comp_continuous (f := fun θ : S => x + t • (θ:X))
      (by fun_prop) (hmem t ht)).aestronglyMeasurable
  · exact fun t ht => Eventually.of_forall fun θ => hC _ (hmem t ht θ)
  · exact integrable_const _
  · exact Eventually.of_forall fun θ => hu.comp (by fun_prop) (fun s hs => hmem s hs θ)

variable [NeZero m]

private theorem dls_height_rpow (_hr : 0 < r) :
    dlsHeight f x r = r ^ ((m:ℝ)-1) * dlsSphereMeanSq f x r := by
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (NeZero.one_le : 1 ≤ m),Real.rpow_natCast]
  rfl

theorem dlsSphereMeanSq_deriv (hb : IsBounded (Ω : Set X))
    (hmin : IsDirMinimizing Ω f) (hc : ContinuousOn f Ω)
    (hx : ball x R ⊆ (Ω : Set X)) (hr : r ∈ Ioo 0 R) :
    HasDerivAt (dlsSphereMeanSq f x) (2 * dlsBallEnergy f x r / r ^ ((m:ℝ)-1)) r := by
  have h₀ := hr.1
  have hd := (dls_hasDerivAt_height hb hmin hc hx hr).div
    ((hasDerivAt_id' r).rpow_const (p := (m:ℝ)-1) (Or.inl h₀.ne'))
    (Real.rpow_pos_of_pos h₀ _).ne'
  have he : dlsSphereMeanSq f x =ᶠ[𝓝 r] (fun t => dlsHeight f x t / t ^ ((m:ℝ)-1)) := by
    filter_upwards [lt_mem_nhds h₀] with t ht
    rw [dls_height_rpow ht,mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos ht _).ne']
  convert hd.congr_of_eventuallyEq he using 1
  rw [Real.rpow_sub_one h₀.ne' ((m:ℝ)-1)]
  field_simp
  ring

theorem dls_height_pos_of_energy (hb : IsBounded (Ω : Set X))
    (hmin : IsDirMinimizing Ω f) (hc : ContinuousOn f Ω)
    (hx : ball x R ⊆ (Ω : Set X)) (hr : r ∈ Ioo 0 R)
    (hD : 0 < dlsBallEnergy f x r) : 0 < dlsHeight f x r := by
  refine (dls_height_nonneg f x hr.1.le).lt_of_ne ?_
  intro he
  have h : IsLocalMin (dlsHeight f x) r := by
    filter_upwards [lt_mem_nhds hr.1] with t ht
    exact he.symm.trans_le (dls_height_nonneg _ _ ht.le)
  have hh := h.hasDerivAt_eq_zero (dls_hasDerivAt_height hb hmin hc hx hr)
  rw [← he,mul_zero,zero_add] at hh
  exact (mul_pos (by norm_num : (0:ℝ) < 2) hD).ne hh.symm


/-- Integrate the sharp radial decay bound for D via the height identity.
At a zero, the decay exponent is a lower bound for the frequency, uniform
over the full interval of radii. -/
theorem dls_frequency_lower_of_decay (hb : IsBounded (Ω : Set X))
    (hmin : IsDirMinimizing Ω f) (hc : ContinuousOn f Ω)
    (hx : ball x R ⊆ (Ω : Set X)) (hz : f x = Sym.replicate Q 0)
    (hβ : 0 < β) (hdec : DLSRadialInequality Ω f β)
    (hr : r ∈ Ioo 0 R) (hD : 0 < dlsBallEnergy f x r) :
    β ≤ dlsFrequency f x r := by
  let γ := (m:ℝ) - 2 + 2*β
  let A := dlsBallEnergy f x r / r^γ
  let F (t : ℝ) := dlsSphereMeanSq f x t - (A / β) * t ^ (2*β)
  have hr₀ := hr.1
  have hpos : 0 < 2 * β := by positivity
  have hcon : ContinuousOn F (Icc 0 r) :=
    (dlsSphereMeanSq_continuous (hc.mono ((closedBall_subset_ball hr.2).trans hx))).sub
      (continuousOn_const.mul (Real.continuous_rpow_const hpos.le).continuousOn)
  have he (s : ℝ) (hs : s ∈ interior (Icc 0 r)) :
      HasDerivAt F (2 * dlsBallEnergy f x s / s ^ ((m:ℝ)-1) - 2 * A * s ^ (2*β-1)) s := by
    rw [interior_Icc] at hs
    have h := (dlsSphereMeanSq_deriv hb hmin hc hx ⟨hs.1,hs.2.trans hr.2⟩).sub
      (((hasDerivAt_id' s).rpow_const (p := 2*β) (Or.inl hs.1.ne')).const_mul (A/β))
    convert h using 1
    field_simp
  have ha : AntitoneOn F (Icc 0 r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 r) hcon
      (fun t ht => (he t ht).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [(he s hs).deriv,sub_nonpos,div_le_iff₀
      (Real.rpow_pos_of_pos (show 0 < s from by rw [interior_Icc] at hs; exact hs.1) _)]
    rw [interior_Icc] at hs
    have h := dls_energy_decay hmin.sobolev hdec ((ball_subset_ball hr.2.le).trans hx)
      hs.1 hs.2.le
    rw [Real.div_rpow hs.1.le hr₀.le] at h
    rw [mul_assoc,← Real.rpow_add hs.1,show 2*β-1 + ((m:ℝ)-1) = γ from by unfold γ; ring]
    convert mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2 by norm_num) using 1
    unfold A γ
    ring
  have h := ha (left_mem_Icc.mpr hr₀.le) (right_mem_Icc.mpr hr₀.le) hr₀.le
  have hzero : dlsSphereMeanSq f x 0 = 0 := by
    simp [dlsSphereMeanSq,hz,matchingDist_self]
  unfold F at h
  rw [hzero,Real.zero_rpow hpos.ne',mul_zero,sub_zero,sub_nonpos] at h
  have hH := dls_height_pos_of_energy hb hmin hc hx hr hD
  rw [dlsFrequency,le_div_iff₀ hH,dls_height_rpow hr₀]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    (Real.rpow_pos_of_pos hr₀ ((m:ℝ)-1)).le) hβ.le)
  have hγ : r^γ = r ^ ((m:ℝ)-1) * r ^ (2*β) / r := by
    rw [← Real.rpow_add hr₀,← Real.rpow_sub_one hr₀.ne',
      show (m:ℝ)-1 + 2*β - 1 = γ from by unfold γ; ring]
  unfold A
  rw [hγ]
  field_simp
  exact le_rfl

end LeanGeometry.QValued
