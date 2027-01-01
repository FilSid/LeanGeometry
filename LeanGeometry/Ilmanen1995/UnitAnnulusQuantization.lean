module

public import LeanGeometry.Ilmanen1995.RegularAnnularCuts
public import LeanGeometry.Ilmanen1995.MaterialCurvatureRadonMeasure
import all LeanGeometry.Ilmanen1995.RegularBallFluxIdentity
import all LeanGeometry.Ilmanen1995.RegularBallEulerFlux
import all LeanGeometry.Ilmanen1995.RegularBallSignedCurvature
import all LeanGeometry.Ilmanen1995.RegularBallBoundaryComponents
import all LeanGeometry.Ilmanen1995.MaterialSphereFlux
import all LeanGeometry.Ilmanen1995.ExteriorShellCoarea
import all LeanGeometry.Ilmanen1995.AnnularBoundaryCost
import all LeanGeometry.Ilmanen1995.SmallBoundaryCostSelection
import all LeanGeometry.Ilmanen1995.RegularBallWorkBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Quantization of a nearly constant area ratio on a unit annulus

Ilmanen (1995), pp. 22–23. Choose the error weight before imposing the
energy and mass tolerances. On one regular level, the Euler flux bound
and the Fenchel majorant trap the number of boundary components between
two arbitrarily close real numbers. No integral density is assumed.
-/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "J" => Ioo (1 : ℝ) 2

private theorem weighted_annulus_bound {N : ℕ} {b δ τ L a v : ℝ}
    (hb : b ≤ N) (ht : τ ≤ 1/2) (hd : δ ≤ τ/16)
    (hL : 16*((N:ℝ)+1) ≤ L*τ) (hp : 0 < L)
    (hm : a < Real.pi*(3*b+5*δ)) (he : L^3*v < Real.pi*τ/16) :
    a * (1 + L⁻¹) + 4*L^3*v < 3*(Real.pi*(b+τ)) := by
  have ha : a * L⁻¹ ≤ Real.pi*τ/4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hp]
    have hf : 3*b+5*δ ≤ L*τ/4 := by linarith only [ht, hd, hb, hL, Nat.cast_nonneg (α := ℝ) N]
    linarith only [hm, mul_le_mul_of_nonneg_left hf Real.pi_pos.le]
  have ht' : 0 < τ := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) hL) hp.le
  linarith only [hm, ha, he, mul_le_mul_of_nonneg_left hd Real.pi_pos.le, mul_pos Real.pi_pos ht']

private theorem euler_approximation {N : ℕ} {b δ τ L r a v f e χ : ℝ}
    (hb : b ≤ N) (hδ : 0 ≤ δ) (hd : δ ≤ τ/16)
    (hL : 16*((N:ℝ)+1) ≤ L*τ) (h16 : 16 ≤ L)
    (hr : r ∈ J) (hv : 0 ≤ v) (he : L^3*v < Real.pi*τ/16)
    (ha : Real.pi*(b-δ)*r^2 ≤ a)
    (hwork : a * (2-L⁻¹) - 2*L*v ≤ r*f)
    (herr : e < Real.pi*τ/4)
    (hflux : f/r ≤ 2*Real.pi*χ + v/2 + e) :
    b - τ < χ := by
  have hp : 0 < L := by linarith
  have hτ : 0 < τ := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hL) hp.le
  have hr' : 0 < r := zero_lt_one.trans hr.1
  have hr2 : 1 ≤ r^2 := one_le_pow₀ hr.1.le
  have hLv : L*v < Real.pi*τ/16 :=
    (mul_le_mul_of_nonneg_right
      (show L ≤ L^3 by
        simpa using pow_le_pow_right₀ (show 1 ≤ L by linarith) (show 1 ≤ (3:ℕ) by decide)) hv).trans_lt he
  have hp' : 0 ≤ 2-L⁻¹ := sub_nonneg.mpr
    ((inv_le_one_of_one_le₀ (show 1 ≤ L by linarith)).trans (by norm_num))
  have hlb : Real.pi * (b-δ) * L⁻¹ ≤ Real.pi*τ/16 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hL Real.pi_pos.le, Real.pi_pos,
      mul_le_mul_of_nonneg_left hb Real.pi_pos.le, mul_nonneg Real.pi_pos.le hδ]
  have hcoef : 2*Real.pi*b - Real.pi*τ/2 ≤ Real.pi*(b-δ)*(2-L⁻¹) := by
    linarith only [hlb, mul_le_mul_of_nonneg_left hd Real.pi_pos.le, mul_pos Real.pi_pos hτ]
  have hlow : 2*Real.pi*b - Real.pi*τ < f/r := by
    rw [lt_div_iff₀ hr']
    apply lt_of_mul_lt_mul_left _ hr'.le
    linarith only [hwork, mul_le_mul_of_nonneg_right ha hp',
      mul_le_mul_of_nonneg_right hcoef (sq_nonneg r), hLv,
      mul_le_mul_of_nonneg_left hr2 (mul_pos Real.pi_pos hτ).le, mul_pos Real.pi_pos hτ]
  apply lt_of_mul_lt_mul_left _ Real.pi_pos.le
  linarith only [hlow,hflux,herr,hLv,mul_le_mul_of_nonneg_right h16 hv,hv,mul_pos Real.pi_pos hτ]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] {S : ProperImmersedSurfaceSlice M E} (K : S.RadialCoareaKernel 0 1)

local notation "rad" => fun x : M ↦ ‖S.position x-0‖
local notation "shell" => (rad) ⁻¹' J
local notation "outer" => S.position ⁻¹' closedBall 0 2
local notation "κ" => S.radialCurvatureMajorant 0 K.gradient
local notation "energy" => ∫ x in (outer), S.secondFundamentalSq x ∂S.area

private theorem tight_boundary_cost {N : ℕ} {L b τ : ℝ} (hb : b ≤ N) (ht : τ ≤ 1/2)
    (hL : 16*((N:ℝ)+1) ≤ L*τ) (hL' : 16*((N:ℝ)+1) ≤ L)
    (hc : S.area.real (shell) * (1+L⁻¹) + 4*L^3*(energy) < 3*(Real.pi*(b+τ)))
    {P : ℝ → Prop} (hP : ∀ᵐ r ∂volume.restrict J, P r) :
    ∃ r ∈ J, P r ∧ Integrable κ (K.exteriorSlice r) ∧
      Integrable (radialError K) (K.exteriorSlice r) ∧
      (∫ x, κ x ∂K.exteriorSlice r) < 2*Real.pi*(b+τ) ∧
      (∫ x, radialError K x ∂K.exteriorSlice r) < Real.pi*τ/4 := by
  have hp : 0 < L := by linarith only [scale_weight_pos hL']
  have hv := shell_cost_upper K (scale_weight_pos hL')
  let W (x) := (rad) x * edgeCost K L x
  have hw : Measurable W := ((S.proper.continuous.sub continuous_const).norm.measurable.mul
    (measurable_edgeCost K L))
  have hw' (x) : 0 ≤ W x := mul_nonneg (norm_nonneg _) (edgeCost_nonneg K hp.le x)
  obtain ⟨hI,hg,hE⟩ := shell_integral K W hw hw' hv.1
  have heq : (fun r ↦ ∫ x, W x ∂K.exteriorSlice r) =
      fun r ↦ r * ∫ x, edgeCost K L x ∂K.exteriorSlice r :=
    funext fun r ↦ shell_integral_radial_mul_ae K id (edgeCost K L) r
  have hbound := (hE.trans_le hv.2).trans_lt hc
  rw [heq] at hg
  change (∫ r in J, (fun r ↦ ∫ x, W x ∂K.exteriorSlice r) r) < _ at hbound
  rw [heq] at hbound
  obtain ⟨r,hr,⟨hpr,hI'⟩,hcost⟩ := exists_level_weighted_lt (hP.and hI) hg hbound
  have hcoarse := hcost.trans_le (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add hb ht) Real.pi_pos.le) zero_le_two)
  obtain ⟨hx,hy,_,_⟩ := split_weighted_cost K hL' hr hI' hcoarse
  change (∫ x, κ x + L * radialError K x ∂K.exteriorSlice r) < _ at hcost
  rw [integral_add hx (hy.const_mul L),integral_const_mul] at hcost
  have hn := integral_nonneg (μ := K.exteriorSlice r) (f := κ)
    (S.radialCurvatureMajorant_nonneg 0 K.gradient)
  have hn' := integral_nonneg (μ := K.exteriorSlice r) (f := radialError K)
    (fun _ ↦ div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  refine ⟨r,hr,hpr,hx,hy,?_,?_⟩
  · linarith only [hcost, mul_nonneg hp.le hn']
  apply lt_of_mul_lt_mul_left _ hp.le
  have hlt : 2*(b+τ) ≤ L*τ/4 := by linarith only [hb, ht, hL, Nat.cast_nonneg (α := ℝ) N]
  linarith only [hcost, hn, mul_le_mul_of_nonneg_left hlt Real.pi_pos.le]

variable [MeasurableSpace E] [BorelSpace E]

omit [T2Space M] in
private theorem annular_mass_gap {b δ : ℝ}
    (h : ∀ r ∈ Icc (1:ℝ) 2, Real.pi*(b-δ)*r^2 < (surfaceVarifoldMass S.varifold).real (ball 0 r) ∧
      (surfaceVarifoldMass S.varifold).real (closedBall 0 r) < Real.pi*(b+δ)*r^2) :
    S.area.real (shell) < Real.pi*(3*b+5*δ) ∧
    ∀ r ∈ J, Real.pi*(b-δ)*r^2 ≤ S.area.real (S.position ⁻¹' closedBall 0 r) := by
  let := S.area_compact_finite
  have hl (r : ℝ) (hr : r ∈ Icc (1:ℝ) 2) :
      Real.pi*(b-δ)*r^2 < S.area.real (S.position ⁻¹' ball 0 r) := by
    have h₁ := (h r hr).1
    rwa [S.surfaceVarifoldMass_eq,measureReal_def,
      Measure.map_apply S.proper.continuous.measurable measurableSet_ball] at h₁
  constructor
  · have hsub : (shell) ⊆ (outer) \ S.position ⁻¹' ball 0 1 := by
      intro x hx
      exact ⟨mem_closedBall.mpr ((dist_eq_norm _ _).trans_le hx.2.le),
        fun h ↦ hx.1.not_gt ((dist_eq_norm _ _).symm.trans_lt (mem_ball.mp h))⟩
    have hf : S.area (outer) ≠ ⊤ := (S.proper.isCompact_preimage (isCompact_closedBall (0 : E) 2)).measure_lt_top.ne
    have hb : S.position ⁻¹' ball 0 1 ⊆ (outer) :=
      preimage_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
    apply (measureReal_mono hsub (ne_top_of_le_ne_top hf (measure_mono sdiff_subset))).trans_lt
    rw [measureReal_sdiff hb (isOpen_ball.preimage S.proper.continuous).measurableSet hf]
    have hu : S.area.real (outer) < Real.pi*(b+δ)*2^2 := by
      have h₂ := (h 2 (by constructor <;> norm_num)).2
      rwa [S.surfaceVarifoldMass_eq,measureReal_def,
        Measure.map_apply S.proper.continuous.measurable measurableSet_closedBall] at h₂
    linarith only [hl 1 (by constructor <;> norm_num), hu]
  intro r hr
  exact (hl r (Ioo_subset_Icc_self hr)).le.trans (measureReal_mono
    (preimage_mono ball_subset_closedBall)
    (S.proper.isCompact_preimage (isCompact_closedBall _ _)).measure_lt_top.ne)

variable [Nonempty M] [SecondCountableTopology M] [IsManifold IP ∞ M]

set_option maxHeartbeats 800000 in
/-- When the radial mass ratio is close to a bounded real number and the
curvature energy is small, that number is close to a nonnegative integer.
The same tolerance applies to all smooth slices with the given bound. -/
public theorem exists_unit_annulus_quantization (N : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ δ > (0:ℝ), ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M]
      [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
      [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M],
      ∀ S : ProperImmersedSurfaceSlice M E,
      ContMDiff IP 𝓘(ℝ, E) ∞ S.position →
      (∀ j, ContDiffOn ℝ 3 (S.position ∘ S.inverse j) (S.charts j).target) →
      ∀ b : ℝ, 0 ≤ b → b ≤ N → S.curvatureEnergyMeasure.real (closedBall 0 2) < δ →
      (∀ r ∈ Icc (1:ℝ) 2, Real.pi*(b-δ)*r^2 < (surfaceVarifoldMass S.varifold).real (ball 0 r) ∧
        (surfaceVarifoldMass S.varifold).real (closedBall 0 r) < Real.pi*(b+δ)*r^2) →
      ∃ m : ℕ, m ≤ N ∧ |b - (m:ℝ)| < σ := by
  let τ := min σ (1/2)
  have ht : 0 < τ := lt_min hσ (by norm_num)
  have ht' : τ ≤ 1/2 := min_le_right _ _
  let L := 16*((N:ℝ)+1) / τ
  have hp : 0 < L := by unfold L; positivity
  have hL : 16*((N:ℝ)+1) ≤ L*τ := (div_mul_cancel₀ _ ht.ne').ge
  have hL' : 16*((N:ℝ)+1) ≤ L := hL.trans (mul_le_of_le_one_right hp.le (by linarith only [ht']))
  let δ := min (τ/16) (Real.pi*τ/16 / L^3)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hd, ?_⟩
  intro E _ _ _ _ _ M _ _ _ _ _ _ _ _ S hS hSmooth b _ hb hEnergy hm
  have he : L^3 * (∫ x in S.position ⁻¹' closedBall 0 2, S.secondFundamentalSq x ∂S.area) <
      Real.pi*τ/16 := by
    rw [S.curvatureEnergyMeasure_real_apply_of_subset_isCompact measurableSet_closedBall
      Subset.rfl (isCompact_closedBall _ _)] at hEnergy
    exact (lt_div_iff₀' (by positivity : 0 < L^3)).mp (lt_min_iff.mp hEnergy).2
  obtain ⟨hgap,hlow⟩ := annular_mass_gap hm
  have hcost := weighted_annulus_bound hb ht' (min_le_left _ _) hL hp hgap he
  obtain ⟨K⟩ := S.exists_radialCoareaKernel (y := 0) (R := 1) zero_lt_one
  have hSq : ContDiff ℝ ∞ (fun x : E ↦ ‖x-0‖ ^ 2) := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hρ : ContMDiff IP 𝓘(ℝ, ℝ) ∞ (fun x ↦ ‖S.position x-0‖ ^ 2) := hSq.contMDiff.comp hS
  have hreg := (sphere_flux_ae K).and (ae_restrict_of_ae
    (s := J) (K.ae_regularBallInputs (by simp : (∞ : ℕ∞ω) ≠ 0) hρ))
  obtain ⟨r,hr,⟨hf,hreg⟩,hi,hErr,hB,hE⟩ := tight_boundary_cost K hb ht' hL hL' hcost hreg
  obtain ⟨hFull,hReg,_⟩ := hreg hr.1
  have hwork := radialWork_integral_lower (S := S) (y := 0) hp hr.2.le
  rw [hf, sphereFlux] at hwork
  let v := ∫ x in S.position ⁻¹' closedBall 0 r, S.secondFundamentalSq x ∂S.area
  have hv : 0 ≤ v := integral_nonneg S.secondFundamentalSq_nonneg
  have he' : L^3*v < Real.pi*τ/16 :=
    (mul_le_mul_of_nonneg_left (part_energy_le hr.2.le) (by positivity)).trans_lt he
  have hχ := euler_approximation hb hd.le (min_le_left _ _) hL (scale_weight_pos hL') hr hv he'
    (hlow r hr) hwork hE (lower_euler_by_gradient K hr.1 hFull hReg hSmooth hErr)
  have hv' : v < Real.pi/2 := by
    have h1 : 1 ≤ L^3 := one_le_pow₀ (by linarith only [scale_weight_pos hL'])
    linarith only [he', mul_le_mul_of_nonneg_right h1 hv, Real.pi_pos,
      mul_le_mul_of_nonneg_left ht' Real.pi_pos.le]
  obtain ⟨_, _, h₁, h₂⟩ := S.cut_component_bounds 0 (zero_lt_one.trans hr.1).le hReg hv'
  let m := Nat.card (ConnectedComponents ↥(S.position ⁻¹' sphere 0 r))
  have hm' : b - τ < m := hχ.trans_le (by
    exact_mod_cast h₁.trans (Int.ofNat_le.mpr h₂))
  have hm'' : (m:ℝ) < b + τ :=
    lt_of_mul_lt_mul_left
      ((K.two_pi_mul_card_components_le_integral_majorant hr.1 hFull hReg hi).trans_lt hB)
      (by positivity)
  have hmn : (m:ℝ) < N + 1 := by linarith only [hm'', hb, ht']
  exact ⟨m, Nat.le_of_lt_succ (by exact_mod_cast hmn), lt_of_lt_of_le
    (abs_lt.mpr ⟨by linarith only [hm''], by linarith only [hm']⟩) (min_le_left σ (1/2))⟩

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
