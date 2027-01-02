module

public import LeanGeometry.Ilmanen1995.WindowEuler
public import LeanGeometry.Ilmanen1995.CoveringMaterialCut
import all LeanGeometry.Ilmanen1995.RegularBallSignedCurvature
import all LeanGeometry.Ilmanen1995.RegularBallWorkBound
import all LeanGeometry.Ilmanen1995.RegularBallBoundaryComponents
import all LeanGeometry.Ilmanen1995.AnnularBoundaryCost
import all LeanGeometry.Ilmanen1995.MaterialSphereFlux
import all LeanGeometry.Ilmanen1995.ExteriorShellCoarea
public import LeanGeometry.Ilmanen1995.RegularAnnularCuts
import all LeanGeometry.Ilmanen1995.RegularAnnularCuts
import all LeanGeometry.Ilmanen1995.MaterialCoreCoverage
import all LeanGeometry.Ilmanen1995.SimultaneousMaterialFlux
import all LeanGeometry.Ilmanen1995.RegularBallFluxIdentity
import all LeanGeometry.Ilmanen1995.SmallBoundaryCostSelection
import Mathlib.Tactic.NormNum

/-! # Cut topology on the whole window without a lower area hypothesis -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace ENNReal Manifold unitInterval

local notation "Plane" => ℝ × ℝ
local notation "std" => Module.Basis.finTwoProd ℝ
local notation "J°" => Ioo (0 : ℝ) 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
namespace ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  {S : ProperImmersedSurfaceSlice M E} {y : E} (K : S.RadialCoareaKernel y 1)
  [BorelSpace M]

local notation "J" => Ioo (1 : ℝ) 2
local notation "rad" => fun x : M ↦ ‖S.position x-y‖
local notation "shell" => (rad) ⁻¹' J
local notation "outer" => S.position ⁻¹' Metric.closedBall y 2

variable [T2Space M]
local notation "work" => radialWork S y
local notation "density" => S.secondFundamentalSq
local notation "κ" => S.radialCurvatureMajorant y K.gradient
local notation "energy" => ∫ x in (outer), density x ∂S.area
variable {r : ℝ}
local notation "cut" => S.position ⁻¹' Metric.closedBall y r
local notation "sph" => S.position ⁻¹' Metric.sphere y r


local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
variable [Nonempty M] [SecondCountableTopology M] [IsManifold IP ∞ M] [MeasurableSpace E] [BorelSpace E]

omit [Nonempty M] [SecondCountableTopology M] [IsManifold IP ∞ M] [MeasurableSpace E] [BorelSpace E] in
private theorem weighted_boundary_cost {F : Set ℝ}
    (hF : IsCompact F) (hsub : F ⊆ J) (hvF : 1/2 < volume.real F)
    {m : ℕ} {L : ℝ} (hL : 16*((m:ℝ)+1) ≤ L)
    (hm : S.area.real (shell) < Real.pi*(m:ℝ)/4)
    (he : L^3 * (energy) < Real.pi/16)
    {P : ℝ → Prop} (hP : ∀ᵐ r ∂volume.restrict J, P r) :
    ∃ r ∈ F, P r ∧
    Integrable κ (K.exteriorSlice r) ∧ Integrable (radialError K) (K.exteriorSlice r) ∧
    (∫ x, κ x ∂K.exteriorSlice r) < 2*Real.pi*((m:ℝ)+1/2) ∧
    L * (∫ x, radialError K x ∂K.exteriorSlice r) < 2*Real.pi*((m:ℝ)+1/2) := by
  have hp : 0 ≤ L := by linarith [scale_weight_pos hL]
  have hv := shell_cost_upper K (scale_weight_pos hL)
  let W (x) := (rad) x * edgeCost K L x
  have hW : Measurable W := (S.proper.continuous.sub continuous_const).norm.measurable.mul
    (measurable_edgeCost K L)
  have hW0 (x) : 0 ≤ W x := mul_nonneg (norm_nonneg _) (edgeCost_nonneg K hp x)
  obtain ⟨hI,hg,hE⟩ := shell_integral K W hW hW0 hv.1
  have hWeq : (fun r ↦ ∫ x, W x ∂K.exteriorSlice r) =
      fun r ↦ r * ∫ x, edgeCost K L x ∂K.exteriorSlice r :=
    funext fun r ↦ shell_integral_radial_mul_ae K id (edgeCost K L) r
  have hlim : S.area.real (shell) * (1+L⁻¹) + 4*L^3 * (energy) <
      Real.pi*((m:ℝ)+1/2) := by
    have hl : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [scale_weight_pos hL])
    linarith only [mul_le_mul_of_nonneg_left hl (measureReal_nonneg (μ := S.area) (s := shell)),
      hm,he,Real.pi_pos,mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) m)]
  have hbound := (hE.trans_le hv.2).trans_lt hlim
  let a := Real.pi*((m:ℝ)+1/2)
  have ha : 0 < a := by unfold a; positivity
  have hex : ∃ r ∈ F, (P r ∧ Integrable W (K.exteriorSlice r)) ∧
      (∫ x, edgeCost K L x ∂K.exteriorSlice r) < 2*a := by
    by_contra! hn
    have hl : ∀ᵐ r ∂volume.restrict F, 2*a ≤ ∫ x, W x ∂K.exteriorSlice r := by
      filter_upwards [ae_restrict_mem hF.measurableSet,
        ae_mono (Measure.restrict_mono hsub le_rfl) (hP.and hI)] with r hr hri
      rw [show (∫ x, W x ∂K.exteriorSlice r) = _ from congrFun hWeq r]
      exact (le_mul_of_one_le_left (by positivity : 0 ≤ 2*a) (hsub hr).1.le).trans
        (mul_le_mul_of_nonneg_left (hn r hr hri) (zero_le_one.trans (hsub hr).1.le))
    have hh := (integral_mono_ae (integrableOn_const (C := 2*a) hF.measure_lt_top.ne)
      (hg.mono_set hsub) hl).trans ((setIntegral_mono_set hg
        (Eventually.of_forall fun _ ↦ integral_nonneg (f := W) hW0) (Eventually.of_forall hsub)))
    rw [setIntegral_const,smul_eq_mul] at hh
    have hlt : volume.real F * (2*a) < a := hh.trans_lt hbound
    linarith only [hlt,mul_lt_mul_of_pos_right hvF ha]
  obtain ⟨r,hrF,⟨hpr,hI'⟩,hc⟩ := hex
  have hr := hsub hrF
  obtain ⟨hk,he',hb,_⟩ := split_weighted_cost K hL hr hI' hc
  refine ⟨r,hrF,hpr,hk,he',hb,?_⟩
  unfold edgeCost a at hc
  rw [integral_add hk (he'.const_mul L),integral_const_mul] at hc
  linarith only [hc, integral_nonneg (μ := K.exteriorSlice r) (f := κ) (S.radialCurvatureMajorant_nonneg y K.gradient)]

/-- At some radius in the entire annulus the material cut consists of at most
`m` disk components, with total boundary curvature excess of order `1/L`. -/
public theorem exists_window_cut {F : Set ℝ}
    (hF : IsCompact F) (hsub : F ⊆ J) (hvF : 1/2 < volume.real F)
    (P : S.RadialCoareaKernel y 1 → ℝ → Prop)
    (hP : ∀ K, ∀ᵐ r ∂volume.restrict J, P K r)
    (hS : ContMDiff IP 𝓘(ℝ, E) ∞ S.position)
    (hSmooth : ∀ j, ContDiffOn ℝ 3 (S.position ∘ S.inverse j) (S.charts j).target)
    {m : ℕ} {L : ℝ} (hL : 16*((m:ℝ)+1) ≤ L)
    (hm : S.area.real (shell) < Real.pi*(m:ℝ)/4)
    (he : L^3 * (energy) < Real.pi/16) :
    ∃ (K : S.RadialCoareaKernel y 1) (r : ℝ) (n : ℕ), n ≤ m ∧ r ∈ F ∧ P K r ∧
      S.IsCoveringMaterialCut y 1 r n ∧
      (S.position ⁻¹' Metric.sphere y r) ⊆ ⋃ j, (K.chart j).source ∧
      Integrable (S.radialCurvatureMajorant y K.gradient) (K.exteriorSlice r) ∧
      (∫ x, S.radialCurvatureMajorant y K.gradient x ∂K.exteriorSlice r) <
        2*Real.pi*n + 5*Real.pi*((m:ℝ)+1)/L := by
  obtain ⟨K⟩ := S.exists_radialCoareaKernel (y := y) (R := 1) zero_lt_one
  have hSq : ContDiff ℝ ∞ (fun x : E ↦ ‖x-y‖ ^ 2) := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hρ : ContMDiff IP IR ∞ (fun x ↦ ‖S.position x-y‖ ^ 2) := hSq.contMDiff.comp hS
  have hp := (sphere_flux_ae K).and (ae_restrict_of_ae
    (s := J) (K.ae_regularBallInputs (by simp : (∞ : ℕ∞ω) ≠ 0) hρ))
  obtain ⟨r,hrF,⟨⟨_,hreg⟩,hloc,hProp⟩,hi,hErr,hB,hE⟩ := weighted_boundary_cost K hF hsub hvF hL hm he (hp.and ((simultaneous_flux K).and (hP K)))
  have hr := hsub hrF
  obtain ⟨hFull,hReg,hLevel⟩ := hreg hr.1
  let n := Nat.card (ConnectedComponents ↥(S.position ⁻¹' Metric.sphere y r))
  have hfen : 2*Real.pi*n ≤
      ∫ x, S.radialCurvatureMajorant y K.gradient x ∂K.exteriorSlice r :=
    K.two_pi_mul_card_components_le_integral_majorant hr.1 hFull hReg hi
  have hn : n ≤ m := by
    have hlt : 2 * Real.pi * (n:ℝ) < 2 * Real.pi * ((m:ℝ)+1) := by
      linarith only [hfen,hB,Real.pi_pos]
    exact Nat.le_of_lt_succ (by exact_mod_cast lt_of_mul_lt_mul_left hlt (by positivity))
  have hpos : 0 < L := by linarith only [scale_weight_pos hL]
  have euler := integral_majorant_le_euler K hr.1 hFull hReg hSmooth hi hErr
  have hlin : 1 ≤ L^2 := one_le_pow₀ (by linarith only [scale_weight_pos hL])
  have hpart : L * (∫ x in (S.position ⁻¹' Metric.closedBall y r), density x ∂S.area) < Real.pi/16 := by
    have hnon : 0 ≤ (∫ x in (S.position ⁻¹' Metric.closedBall y r), density x ∂S.area) := integral_nonneg fun x ↦ S.secondFundamentalSq_nonneg x
    have hll : L ≤ L^3 := by nlinarith only [mul_le_mul_of_nonneg_right hlin hpos.le]
    exact ((mul_le_mul_of_nonneg_right hll hnon).trans
      (mul_le_mul_of_nonneg_left (part_energy_le hr.2.le) (by positivity))).trans_lt he
  have hsmall : (∫ x in (S.position ⁻¹' Metric.closedBall y r), density x ∂S.area) < Real.pi/2 := by
    apply lt_of_mul_lt_mul_left _ hpos.le
    linarith only [hpart,Real.pi_pos,mul_le_mul_of_nonneg_left (scale_weight_pos hL) Real.pi_pos.le]
  unfold radialError at hE
  have hb : (∫ x, S.radialCurvatureMajorant y K.gradient x ∂K.exteriorSlice r) <
      2*Real.pi*(materialEulerCharacteristic ↥(S.position ⁻¹' Metric.closedBall y r) : ℝ) + 5*Real.pi*((m:ℝ)+1)/L := by
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ hpos]
    linarith only [mul_le_mul_of_nonneg_left euler hpos.le,hpart,hE,Real.pi_pos,
      mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) m)]
  have hgap : 5 * Real.pi * ((m:ℝ)+1)/L < Real.pi := by
    rw [div_lt_iff₀ hpos]
    linarith only [mul_le_mul_of_nonneg_left hL Real.pi_pos.le,Real.pi_pos,
      mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) m)]
  have hχ : (n:ℤ) ≤ materialEulerCharacteristic ↥(S.position ⁻¹' Metric.closedBall y r) := by
    by_contra! hlt
    have hle : (materialEulerCharacteristic ↥(S.position ⁻¹' Metric.closedBall y r) : ℝ) + 1 ≤ (n:ℝ) := by
      exact_mod_cast Int.add_one_le_of_lt hlt
    linarith only [hfen,hb,hgap,Real.pi_pos,mul_le_mul_of_nonneg_left hle Real.pi_pos.le]
  have htop := exact_counts_of_regular_ball (zero_lt_one.trans hr.1).le hReg hρ hLevel hsmall hχ
    (show Nat.card (ConnectedComponents ↥(S.position ⁻¹' Metric.sphere y r)) ≤ n from le_rfl)
  rw [htop.2.2.2.2.2.1, Int.cast_natCast] at hb
  refine ⟨K,r,n,hn,hrF,hProp,⟨by simpa using hr,hReg,htop,?_⟩,hFull,hi,hb⟩
  intro s hs ha
  rw [S.surfaceVarifoldMass_eq,measureReal_def, Measure.map_apply S.proper.continuous.measurable
    measurableSet_ball] at ha
  have hL' : 16 * ((n:ℝ)+1) ≤ L := by linarith only [hL,Nat.cast_le (α := ℝ) |>.mpr hn]
  exact core_meets_components K hr hs hL' he ha hFull hReg hi
    (by linarith only [hb,hgap]) htop hloc

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
