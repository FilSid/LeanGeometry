module

public import LeanGeometry.GMT.QValued.DLSIsolatedModel
public import LeanGeometry.GMT.QValued.DLSBlowup
import LeanGeometry.GMT.QValued.DLSVariationLabels

/-! # The unique tangent controls all small circles about a collapsed point -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti InnerProductSpace TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {n P Q : ℕ} {Ω : Opens (Source 2)} {f g : Source 2 → Sym (Source n) Q}
local notation "μΩ" => volume.restrict (Ω : Set (Source 2))

variable {x y : Source 2} {r R α : ℝ}
local notation "X" => Source 2
variable {K L : ℕ} {A B' : Sym (Source n) Q}
local notation "Y" => Source n
local notation "Z" => Sym Y Q
local notation "o" => Sym.replicate Q (0:Y)

local notation "𝔹" => ball (0:X) 1
local notation "𝒟" => dlsUnitBall X
local notation "𝔻" => ball (0:ℂ) 1
local notation "𝒰" => dlsUnitBall ℂ
local notation "μ" => volume.restrict 𝔻

local notation "𝔹c" => closedBall (0:X) 1
local notation "ν" => volume.restrict 𝔹
variable {ι : Type} [Fintype ι] {k : ι → ℕ}
local notation "𝔓" => (𝔹c \ {(0:X)})
variable {a A₀ : Source 2 → ∀ i, Sym (Source n) (k i)} {δ : Source 2 → ℝ}
local notation "𝕊" => sphere (0:X) 1
local notation "𝕊₂" => sphere (0:X) (1/2)
variable {c : Source 2 → ℝ} {ε : ℝ}

theorem DLSFixedSupport.unzoom (hr : 0 < r)
    (h : DLSFixedSupport (fun z => f (x + r • z)) 0) : DLSFixedSupport f x := by
  let e := dlsZoom x hr
  have hx : e x = 0 := by rw [show e = dlsZoom x hr from rfl,dlsZoom_apply,sub_self,smul_zero]
  have he : Tendsto e (𝓝[≠] x) (𝓝[≠] (0:X)) := by
    rw [← hx]
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨e.continuous.continuousAt.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact fun hn => hz (e.injective hn)
  have he' (z : X) : x + r • e z = z :=
    (dlsZoom_symm x hr _).symm.trans (e.symm_apply_apply z)
  filter_upwards [he.eventually h] with z hz
  filter_upwards [e.continuous.continuousAt.eventually hz] with w hw
  simpa only [he'] using hw

structure DLSAngularApproximation (f g : X → Z) (c : X → ℝ) (ε : ℝ) : Prop where
  minimizing : IsDirMinimizing 𝒟 f
  continuous : ContinuousOn f 𝔹c
  zero : f 0 = o
  scale : ContinuousOn c 𝔓
  positive : ∀ z ∈ 𝔓, 0 < c z
  radial : ∀ y z, ‖y‖ = ‖z‖ → c y = c z
  close : ∀ z ∈ 𝔓, dist (dilate (c z) (g ((1/2:ℝ) • dlsDiskDirection z))) (f z) ≤ c z * ε

theorem dls_half_direction_mem (hx : x ∈ 𝔓) :
    ((1/2:ℝ) • dlsDiskDirection x) ∈ 𝕊₂ := by
  have ht : ‖dlsDiskDirection x‖ = 1 := by
    simpa only [mem_sphere,dist_zero_right] using dlsDiskDirection_mem hx
  rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by norm_num),ht,mul_one]

private theorem zoom_minimizing (hr : 0 < r)
    (hm : IsDirMinimizing ⟨ball x r,isOpen_ball⟩ f) :
    IsDirMinimizing 𝒟 (fun z => f (x + r • z)) := by
  have h := dlsZoom_symm_preimage_ball x hr 1
  rw [mul_one,← dlsZoom_reverse x hr] at h
  have he := hm.zoom (U:=𝒟) (-(r⁻¹ • x)) (inv_pos.mpr hr) h
  rw [dlsZoom_reverse x hr] at he
  simpa only [Function.comp_def,dlsZoom_symm] using he

theorem dls_angular_approximation (hm : IsDirMinimizing ⟨ball x R,isOpen_ball⟩ f)
    (hc : ContinuousOn f (ball x R)) (hR : 0 < R) (hz : f x = o)
    (hD : ∀ t ∈ Ioo 0 R, 0 < dlsBallEnergy f x t)
    (ht : TendstoLocallyUniformly (dlsBlowup f x) g (𝓝[>] (0:ℝ))) (hε : 0 < ε) :
    ∃ (r : ℝ) (c : X → ℝ), 0 < r ∧ DLSAngularApproximation (fun z => f (x + r • z)) g c ε := by
  have hU := tendstoLocallyUniformly_iff_forall_isCompact.mp ht 𝕊₂ (isCompact_sphere _ _)
  obtain ⟨s,hs,hclose⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (Metric.tendstoUniformlyOn_iff.mp hU ε hε)
  have hs' : 0 < s := hs
  let r := min s R / 4
  have hr : 0 < r := by unfold r;positivity
  have h₁ : 2*r < R := by unfold r;linarith [min_le_right s R]
  have h₂ : 2*r < s := by unfold r;linarith [min_le_left s R]
  let t (z : X) := (2*r)*‖z‖
  have ht' (z : X) (hz' : z ∈ 𝔓) : t z ∈ Ioo 0 R ∩ Ioo 0 s := by
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz'.2
    have hle : ‖z‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hz'.1
    have hp : 0 < t z := by unfold t;positivity
    have hk := mul_le_of_le_one_right (show 0 ≤ 2*r by positivity) hle
    exact ⟨⟨hp,hk.trans_lt h₁⟩,hp,hk.trans_lt h₂⟩
  let c (z : X) := (dlsBlowupScale f x (t z))⁻¹
  have hp (z : X) (hz' : z ∈ 𝔓) : 0 < dlsBlowupScale f x (t z) :=
    dlsBlowupScale_pos (ht' _ hz').1.1 (hD _ (ht' _ hz').1)
  refine ⟨r,c,hr,zoom_minimizing hr (hm.mono_bounded (U:=⟨ball x r,isOpen_ball⟩)
    isBounded_ball (ball_subset_ball (by linarith : r ≤ R))),?_,?_,?_,
    fun z hz' => inv_pos.mpr (hp _ hz'),?_,?_⟩
  · apply hc.comp' (by fun_prop)
    intro z hz'
    rw [mem_closedBall,dist_zero_right] at hz'
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le hz').trans_lt (by linarith)
  · simpa only [smul_zero,add_zero] using hz
  · obtain ⟨a,L,_,_,hd⟩ := dls_memLp_derivative_labels (Ω:=⟨ball x R,isOpen_ball⟩)
      isBounded_ball hm.sobolev
    have hd' := (dls_ball_energy_ac (Ω:=⟨ball x R,isOpen_ball⟩) hm.sobolev hd hR.le
      (Subset.rfl : ball x R ⊆ ball x R)).1.continuousOn
    rw [uIcc_of_le hR.le] at hd'
    have ht'' : ContinuousOn t 𝔓 := by unfold t;fun_prop
    have he : ContinuousOn (fun z => dlsBallEnergy f x (t z)) 𝔓 :=
      hd'.comp' ht'' (fun _ h => Ioo_subset_Icc_self (ht' _ h).1)
    apply ContinuousOn.inv₀ _ (fun z hz' => (hp z hz').ne')
    simp only [dlsBlowupScale]
    norm_num
    exact he.sqrt.inv₀ (fun z hz' => (Real.sqrt_pos.mpr (hD _ (ht' _ hz').1)).ne')
  · intro y z he
    simp only [c,t,he]
  intro z hz'
  let w := (1/2:ℝ) • dlsDiskDirection z
  have hsm : t z • w = r • z := by
    have hn := norm_ne_zero_iff.mpr (show z ≠ 0 from hz'.2)
    unfold t w dlsDiskDirection
    simp only [smul_smul]
    congr 1
    field_simp
  have ht'' : dist (g w) (dlsBlowup f x (t z) w) < ε :=
    hclose (ht' _ hz').2 w (dls_half_direction_mem hz')
  have hh := dls_matchingDist_dilate (c z) (g w) (dlsBlowup f x (t z) w)
  have hc' : 0 < c z := inv_pos.mpr (hp z hz')
  have hi : c z * dlsBlowupScale f x (t z) = 1 := inv_mul_cancel₀ (hp z hz').ne'
  have hL : dilate (c z) (dlsBlowup f x (t z) w) = f (x + r • z) := by
    rw [dlsBlowup,dilate_mul,hi,dilate_one,hsm]
  rw [hL,abs_of_pos hc'] at hh
  exact hh.trans_le (mul_le_mul_of_nonneg_left ht''.le hc'.le)

end LeanGeometry.QValued
