module

public import LeanGeometry.Ilmanen1995.RegularBallFluxIdentity
public import LeanGeometry.Ilmanen1995.AnnularBoundaryCost
public import LeanGeometry.Ilmanen1995.SmallBoundaryCostSelection
public import LeanGeometry.Ilmanen1995.RegularBallWorkBound
public import LeanGeometry.Ilmanen1995.RadialKernelManifoldRegularity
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
import Mathlib.Tactic.FieldSimp

/-! # Regular cuts with the component count predicted by a coarse mass ratio -/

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
local notation "partEnergy" => ∫ x in (cut), density x ∂S.area

local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable [Nonempty M] [SecondCountableTopology M] [IsManifold IP ∞ M]
  [MeasurableSpace E] [BorelSpace E]

/-- A smooth compact material cut with a specified number of components,
one boundary component on each, and total mod-two Euler characteristic
equal to that number. This records no choice of disk parametrization. -/
@[expose] public def HasMaterialCutTopology {X : Type*} [TopologicalSpace X]
    [ChartedSpace Plane X] (A B : Set X) (m : ℕ) : Prop :=
  (∃ P : CompactSmoothSubsurface X ∞, P.carrier = A ∧
    ∀ x : P.carrier, x ∈ P.boundary ↔ x.val ∈ B) ∧
  Finite (ConnectedComponents A) ∧ Finite (ConnectedComponents B) ∧
  Nat.card (ConnectedComponents A) = m ∧ Nat.card (ConnectedComponents B) = m ∧
  materialEulerCharacteristic A = (m:ℤ) ∧
  ∃ h : B ⊆ A, Bijective (continuous_inclusion h).connectedComponentsMap

private theorem exact_counts_of_regular_ball {m : ℕ} (hr : 0 ≤ r)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x-y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (S.charts j x) ≠ 0)
    (hρ : ContMDiff IP IR ∞ (fun x ↦ ‖S.position x-y‖ ^ 2))
    (hLevel : ∀ x, ‖S.position x-y‖ ^ 2 = r ^ 2 →
      mvfderiv IP (fun w ↦ ‖S.position w-y‖ ^ 2) x ≠ 0)
    (he : (partEnergy) < Real.pi/2)
    (hχ : (m:ℤ) ≤ materialEulerCharacteristic ↥(cut))
    (hb : Nat.card (ConnectedComponents ↥(sph)) ≤ m) :
    HasMaterialCutTopology (cut) (sph) m := by
  obtain ⟨hc,hf,h1,h2⟩ := S.cut_component_bounds y hr hReg he
  have h3 : Nat.card (ConnectedComponents ↥(cut)) = m := by omega
  have h4 : Nat.card (ConnectedComponents ↥(sph)) = m := by omega
  have h5 : materialEulerCharacteristic ↥(cut) = (m:ℤ) := by omega
  obtain ⟨P,hP,hBd⟩ := S.exists_closedBallSmoothSubsurface y (by simp : (∞ : ℕ∞ω) ≠ 0)
    hr hρ hLevel
  refine ⟨⟨P,hP,hBd⟩,hc,hf,h3,h4,h5,preimage_mono Metric.sphere_subset_closedBall,?_⟩
  let := Fintype.ofFinite (ConnectedComponents ↥(cut))
  let := Fintype.ofFinite (ConnectedComponents ↥(sph))
  exact (Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨S.sphere_surjects_components y he, by simpa only [Nat.card_eq_fintype_card] using h4.trans h3.symm⟩

private theorem good_cut_of_bounds {m : ℕ} {L : ℝ} (hL : 16*((m:ℝ)+1) ≤ L)
    (he : L^3 * (energy) < Real.pi/16)
    (ha : Real.pi * ((m:ℝ)-1/4) * r^2 ≤ S.area.real (cut))
    (hSmooth : ∀ j, ContDiffOn ℝ 3 (S.position ∘ S.inverse j) (S.charts j).target)
    (hr : r ∈ J) (hFull : S.position ⁻¹' Metric.sphere y r ⊆ ⋃ j, (K.chart j).source)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x-y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (S.charts j x) ≠ 0)
    (hρ : ContMDiff IP IR ∞ (fun x ↦ ‖S.position x-y‖ ^ 2))
    (hLevel : ∀ x, ‖S.position x-y‖ ^ 2 = r ^ 2 →
      mvfderiv IP (fun w ↦ ‖S.position w-y‖ ^ 2) x ≠ 0)
    (hF : ballFlux S y r = sphereFlux K r)
    (hκ : Integrable κ (K.exteriorSlice r)) (hErr : Integrable (radialError K) (K.exteriorSlice r))
    (hB : (∫ x, κ x ∂K.exteriorSlice r) < 2*Real.pi*((m:ℝ)+1/2))
    (hE : (∫ x, radialError K x ∂K.exteriorSlice r) < Real.pi/8) :
    HasMaterialCutTopology (cut) (sph) m := by
  have hp : 0 < L := by linarith [scale_weight_pos hL]
  have he' : L^3*(partEnergy) < Real.pi/16 :=
    (mul_le_mul_of_nonneg_left (part_energy_le hr.2.le) (by positivity)).trans_lt he
  have hv : 0 ≤ (partEnergy) := integral_nonneg fun x ↦ S.secondFundamentalSq_nonneg x
  obtain ⟨hv',hwork⟩ := small_energy_work hL hr hv he' ha (radialWork_integral_lower hp hr.2.le)
  rw [hF,sphereFlux] at hwork
  have hχ := lower_chi_of_flux hr hv' hE hwork
    (lower_euler_by_gradient K hr.1 hFull hReg hSmooth hErr)
  refine exact_counts_of_regular_ball (zero_lt_one.trans hr.1).le hReg hρ hLevel hv' hχ ?_
  have hb := (K.two_pi_mul_card_components_le_integral_majorant hr.1 hFull hReg hκ).trans_lt hB
  have hb' : 2 * Real.pi * (Nat.card (ConnectedComponents ↥(sph)) : ℝ) <
      2 * Real.pi * ((m:ℝ)+1) := by linarith only [hb,Real.pi_pos]
  have hh := lt_of_mul_lt_mul_left hb' (by positivity)
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

/-- On one unit annulus, a two-sided mass comparison and a small integral
of the squared second fundamental form give an actual regular cut with
exact component, boundary and mod-two Euler counts. The comparison is
only a coarse one, with fixed slack independent of the surface. -/
public theorem exists_regular_cut_of_annular_bounds
    (hS : ContMDiff IP 𝓘(ℝ, E) ∞ S.position)
    (hSmooth : ∀ j, ContDiffOn ℝ 3 (S.position ∘ S.inverse j) (S.charts j).target)
    {m : ℕ} {L : ℝ} (hL : 16*((m:ℝ)+1) ≤ L)
    (hm : S.area.real (shell) < Real.pi*(3*(m:ℝ)+1))
    (he : L^3 * (energy) < Real.pi/16)
    (ha : ∀ r ∈ J, Real.pi * ((m:ℝ)-1/4) * r^2 ≤
      S.area.real (S.position ⁻¹' Metric.closedBall y r)) :
    ∃ r ∈ J, (∀ j x, x ∈ (S.charts j).source → ‖S.position x-y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (S.charts j x) ≠ 0) ∧
      HasMaterialCutTopology (S.position ⁻¹' Metric.closedBall y r)
        (S.position ⁻¹' Metric.sphere y r) m := by
  obtain ⟨K⟩ := S.exists_radialCoareaKernel (y := y) (R := 1) zero_lt_one
  have hSq : ContDiff ℝ ∞ (fun x : E ↦ ‖x-y‖ ^ 2) := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hρ : ContMDiff IP IR ∞ (fun x ↦ ‖S.position x-y‖ ^ 2) := hSq.contMDiff.comp hS
  have hp := (sphere_flux_ae K).and (ae_restrict_of_ae
    (s := J) (K.ae_regularBallInputs (by simp : (∞ : ℕ∞ω) ≠ 0) hρ))
  obtain ⟨r,hr,⟨hf,hreg⟩,hi,hErr,hB,hE⟩ := good_boundary_cost K hL hm he hp
  obtain ⟨hFull,hReg,hLevel⟩ := hreg hr.1
  exact ⟨r,hr,hReg,good_cut_of_bounds K hL he (ha r hr) hSmooth hr hFull hReg hρ hLevel
    hf hi hErr hB hE⟩

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
