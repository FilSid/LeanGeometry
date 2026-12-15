module

public import LeanGeometry.Ilmanen1995.MaterialCoreCoverage
public import LeanGeometry.Ilmanen1995.RegularAnnularCuts
import all LeanGeometry.Ilmanen1995.RegularAnnularCuts
import all LeanGeometry.Ilmanen1995.MaterialCoreCoverage
import all LeanGeometry.Ilmanen1995.SimultaneousMaterialFlux
import all LeanGeometry.Ilmanen1995.RegularBallFluxIdentity
import all LeanGeometry.Ilmanen1995.SmallBoundaryCostSelection
import Mathlib.Tactic.NormNum

/-! # One good cut controls all inner radii with enough area -/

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
variable [Nonempty M] [SecondCountableTopology M] [IsManifold IP ∞ M] [MeasurableSpace E] [BorelSpace E]

private theorem exists_core_cut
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
        (S.position ⁻¹' Metric.sphere y r) m ∧
      ∀ s ∈ Ioc (0:ℝ) 1, Real.pi*((m:ℝ)-1/8)*s^2 ≤ S.area.real (S.position ⁻¹' Metric.ball y s) →
        CoversMaterialComponents (S.position ⁻¹' Metric.ball y s)
          (S.position ⁻¹' Metric.closedBall y r) := by
  obtain ⟨K⟩ := S.exists_radialCoareaKernel (y := y) (R := 1) zero_lt_one
  have hSq : ContDiff ℝ ∞ (fun x : E ↦ ‖x-y‖ ^ 2) := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hρ : ContMDiff IP IR ∞ (fun x ↦ ‖S.position x-y‖ ^ 2) := hSq.contMDiff.comp hS
  have hp := (sphere_flux_ae K).and (ae_restrict_of_ae
    (s := J) (K.ae_regularBallInputs (by simp : (∞ : ℕ∞ω) ≠ 0) hρ))
  obtain ⟨r,hr,⟨⟨hf,hreg⟩,hloc⟩,hi,hErr,hB,hE⟩ := good_boundary_cost K hL hm he (hp.and (simultaneous_flux K))
  obtain ⟨hFull,hReg,hLevel⟩ := hreg hr.1
  have htop := good_cut_of_bounds K hL he (ha r hr) hSmooth hr hFull hReg hρ hLevel
    hf hi hErr hB hE
  exact ⟨r,hr,hReg,htop,fun s hs ha ↦
    core_meets_components K hr hs hL he ha hFull hReg hi hB htop hloc⟩

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
