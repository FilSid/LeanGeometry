module

public import LeanGeometry.GMT.QValued.DLSRateCompetitor
public import LeanGeometry.GMT.QValued.DLSEnergyDecayPlanar
public import LeanGeometry.GMT.QValued.DLSBlowup
import LeanGeometry.GMT.QValued.DLSSphereBoundary
import LeanGeometry.GMT.QValued.DLSTraceOperator
import LeanGeometry.GMT.QValued.DLSTraceBall
import LeanGeometry.GMT.QValued.DLSVariationLocal
import LeanGeometry.GMT.QValued.DLSVariationIntegrable

/-! # The boundary comparison (5.15) and frequency inequality (5.11) -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Metric Filter Set Bornology
open scoped Topology
attribute [local instance] matchingMetric

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))
local notation "𝔹" => (ball (0:Source 2) 1)
local notation "𝒟" => (dlsUnitBall (Source 2))
local notation "X" => Source 2
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "𝓝₊" => 𝓝[>] (0:ℝ)

variable {n Q : ℕ} {α γ R r : ℝ} {x : X} {f g : X → Sym (Source n) Q}
local notation "V" => (Opens.mk (ball x R) isOpen_ball)
local notation "D" => dlsBallEnergy f x
local notation "H" => dlsHeight f x
local notation "I" => dlsFrequency f x

private theorem trace_mass (hr : 0 < r) (hc : ContinuousOn f (closedBall x r))
    (ht : HasSobolevTrace ⟨ball x r,isOpen_ball⟩ f g) :
    dlsCircleMass (g ∘ dlsCirclePoint x r) = H r / r := by
  have hc' : ContinuousOn f (closure (ball x r)) := by rw [closure_ball _ hr.ne']; exact hc
  have he := ((IsDLSLipschitzDomain.ball (n:=1) x r).trace_iff_continuousOn
    isBounded_ball hc' EventuallyEq.rfl).mp ht
  have he' := dls_ae_spheres_of_boundary x hr (P:=fun y => g y = f y) he
  have hA := dlsUnitDirection_measurePreserving.quasiMeasurePreserving.ae he'
  have hs : Continuous (fun θ : S => f (x + r • (θ:X))) :=
    hc.comp_continuous (f:=fun θ : S => x + r • (θ:X)) (by fun_prop)
      (fun _ => mem_closedBall.mpr (dls_dist_polar x hr.le _).le)
  let F (y : X) := matchingDist (f y) (Sym.replicate Q 0)^2
  have hi : Integrable (fun θ : S => F (x + r • (θ:X))) σ :=
    ((hs.dist (continuous_const (y:=Sym.replicate Q 0))).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heq : H r = r * ∫ t in 𝓘, F (dlsCirclePoint x r t) := (dls_surface_integral_angles hi).2
  rw [heq,mul_div_cancel_left₀ _ hr.ne']
  apply integral_congr_ae
  filter_upwards [hA] with t ht
  change g (dlsCirclePoint x r t) = f (dlsCirclePoint x r t) at ht
  simp only [Function.comp_apply,F,ht]

variable [NeZero n] [NeZero Q]

private theorem rate_ball {T : ℝ} (ha : 0 < α) (hγ : 0 < γ)
    (hgap : ∀ P : ℕ, 0 < P → P ≤ Q → (α+γ)*P ≤ ⌊α*P⌋ + (1:ℝ))
    (hm : IsDirMinimizing ⟨ball x r,isOpen_ball⟩ f)
    (hc : ContinuousOn f (closedBall x r))
    (ht : HasSobolevTrace ⟨ball x r,isOpen_ball⟩ f g)
    (hg : HasPlanarBoundaryEnergy x r g T) :
    (2*α+γ)*D r ≤ r*T + α*(α+γ)*(H r/r) := by
  have hr := hg.1
  have hf := hm.sobolev.hasBallEnergy
  obtain ⟨v,e,hv,hv',hb,hle⟩ := dls_rate_competitor (NeZero.pos Q)
    ((hasPlanarBoundaryEnergy_iff hr).mp hg) ha hγ hgap
  rw [← trace_mass hr hc ht]
  obtain ⟨d',hd',hmin⟩ := hm
  rw [hf.unique hd']
  have hw := hv.zoom_disk x hr
  refine (mul_le_mul_of_nonneg_left (hmin _ e hw ?_) (by positivity : 0 ≤ 2*α+γ)).trans hle
  apply ((IsDLSLipschitzDomain.ball (n:=1) x r).sameTrace_iff isBounded_ball hw.1 hf.1
    (hv'.zoom_disk hv x hr) ht).mpr
  filter_upwards [dls_ae_frontier ⟨ball x r,isOpen_ball⟩] with y hy
  have he : dlsZoom x hr y ∈ frontier 𝔹 := by
    change y ∈ dlsZoom x hr ⁻¹' frontier 𝔹
    rw [Homeomorph.preimage_frontier,dlsZoom_preimage_unit]
    exact hy
  rw [frontier_ball _ one_ne_zero,mem_sphere,dist_zero_right] at he
  obtain ⟨t,ht',he'⟩ := dlsUnitCircle_surj he
  rw [Function.comp_apply,← he',hb t ht',he',← dlsZoom_symm x hr,Homeomorph.symm_apply_apply]

/-- Comparison with a two-power filling, DLS (5.15). -/
theorem dls_formula_5_15 (ha : 0 < α) (hγ : 0 < γ)
    (hgap : ∀ P : ℕ, 0 < P → P ≤ Q → (α+γ)*P ≤ ⌊α*P⌋ + (1:ℝ))
    (hm : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R)) (hR : 0 < R) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), DifferentiableAt ℝ D r ∧
      (2*α+γ)*D r ≤ r*deriv D r/2 + α*(α+γ)*(H r/r) := by
  obtain ⟨_,_,_,_,hd⟩ := dls_memLp_derivative_labels isBounded_ball hm.sobolev
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    dls_ae_planar_boundary_energy hm.sobolev hd,
    dls_planar_equipartition isBounded_ball hm hd hR (Subset.refl _)] with r hr hg he
  obtain ⟨g,ht,hg⟩ := hg
  have hm' := hm.mono isBounded_ball (U:=⟨ball x r,isOpen_ball⟩) (ball_subset_ball hr.2.le)
  have h := rate_ball ha hγ hgap hm' (hc.mono (closedBall_subset_ball hr.2)) ht hg
  refine ⟨he.differentiableAt,?_⟩
  rw [he.deriv]
  linarith only [h]

/-- The quantitative frequency inequality (5.11). The derivative exists on
the same full-measure set as the comparison. -/
theorem dls_formula_5_11 (ha : 0 < α)
    (hm : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R)) (hR : 0 < R)
    (hD : ∀ r ∈ Ioo 0 R, 0 < D r) :
    ∃ γ > (0:ℝ), ∀ᵐ r ∂volume.restrict (Ioo 0 R),
      DifferentiableAt ℝ I r ∧ (2/r)*(α+γ-I r)*(I r-α) ≤ deriv I r := by
  obtain ⟨γ,hγ,hgap⟩ := dls_uniform_gap α Q
  refine ⟨γ,hγ,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo,dls_formula_5_15 ha hγ hgap hm hc hR]
    with r hr he
  have hH := dls_hasDerivAt_height isBounded_ball hm hc (Subset.refl _) hr
  have hp := dls_height_pos_of_energy isBounded_ball hm hc (Subset.refl _) hr (hD _ hr)
  have hi := ((hasDerivAt_id' r).fun_mul he.1.hasDerivAt).div hH hp.ne'
  rw [show (fun t => t * D t) / H = I from rfl] at hi
  refine ⟨hi.differentiableAt,?_⟩
  have h := mul_nonneg (by positivity : 0 ≤ 2 / H r) (sub_nonneg.mpr he.2)
  rw [← sub_nonneg,hi.deriv]
  unfold dlsFrequency
  have hr' := hr.1
  norm_num only [Nat.cast_ofNat]
  convert h using 1
  field_simp
  ring

end LeanGeometry.QValued
