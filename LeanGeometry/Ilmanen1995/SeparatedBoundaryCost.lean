module

public import LeanGeometry.Ilmanen1995.SimultaneousMaterialFlux
public import LeanGeometry.Ilmanen1995.BoundaryComponentFenchel
import all LeanGeometry.Ilmanen1995.RegularBallFluxIdentity
import all LeanGeometry.Ilmanen1995.MaterialSphereFlux
import all LeanGeometry.Ilmanen1995.RadialTestDivergence
import all LeanGeometry.Ilmanen1995.RadialVariationTests
import all LeanGeometry.Ilmanen1995.ExteriorShellCoarea
import all LeanGeometry.Ilmanen1995.CountableMaterialPatches
import all LeanGeometry.Ilmanen1995.RegularBallSignedCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # An extra boundary component exhausts the curvature budget -/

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
variable [SecondCountableTopology M] [IsManifold IP ∞ M] [MeasurableSpace E] [BorelSpace E]

omit [SecondCountableTopology M] [IsManifold IP ∞ M] [MeasurableSpace E] [BorelSpace E]
    [T2Space M] [BorelSpace M] in
private theorem grad_le_cost (hr : 1 < r) {x : M} (hx : ‖S.position x-y‖ = r) :
    ‖K.gradient x‖ ≤ r * κ x := by
  have h := zero_lt_one.trans hr
  have hG : ‖K.gradient x‖ ≤ 1 := by
    rw [exterior_gradient_projection K (hx.symm ▸ hr)]
    obtain ⟨P,_,hP⟩ := (S.tangentPlane x).property
    rw [← hP]
    apply (P.norm_starProjection_apply_le _).trans
    rw [norm_smul,hx,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ h.ne']
  unfold radialCurvatureMajorant
  rw [hx]
  rcases (norm_nonneg (K.gradient x)).eq_or_lt with hz|hz
  · simp [← hz]
  field_simp
  nlinarith only [mul_nonneg h.le (Real.sqrt_nonneg (S.secondFundamentalSq x)),
    pow_le_pow_left₀ hz.le hG 2]

omit [SecondCountableTopology M] [IsManifold IP ∞ M] [MeasurableSpace E] [BorelSpace E]
    [T2Space M] in
private theorem flux_le_cost {U : Set M} (hr : 1 < r)
    (hInt : Integrable κ (K.exteriorSlice r)) :
    sphereFluxOn K U r ≤ r^2 * ∫ x in U, κ x ∂K.exteriorSlice r := by
  have hp := zero_lt_one.trans hr
  have hg : ∀ᵐ x ∂(K.exteriorSlice r).restrict U, ‖K.gradient x‖ ≤ r * κ x :=
    ae_restrict_of_ae ((exterior_radial_ae K r).mono fun _ hx ↦ grad_le_cost K hr hx)
  have hk := (hInt.const_mul r).integrableOn (s := U)
  have hf : IntegrableOn (fun x ↦ ‖K.gradient x‖) U (K.exteriorSlice r) := by
    refine hk.mono' K.continuous_gradient.norm.aestronglyMeasurable ?_
    exact hg.mono fun x h ↦ (Real.norm_of_nonneg (norm_nonneg _)).trans_le h
  have h := integral_mono_ae hf hk hg
  rw [integral_const_mul] at h
  rw [sphereFluxOn,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left h hp.le

omit [SecondCountableTopology M] [IsManifold IP ∞ M] [MeasurableSpace E] [BorelSpace E] in
private theorem separated_cost_impossible {U : Set M} {m : ℕ} (hU : IsOpen U) (hr : 1 < r)
    (hFull : S.position ⁻¹' Metric.sphere y r ⊆ ⋃ j, (K.chart j).source)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x-y‖^2 = r^2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z)-y‖^2) (S.charts j x) ≠ 0)
    (hInt : Integrable κ (K.exteriorSlice r))
    (hc : (∫ z, κ z ∂K.exteriorSlice r) < 2*Real.pi*((m:ℝ)+1/2))
    (hb : (2*Real.pi*(m:ℝ)-Real.pi) * r^2 < sphereFluxOn K U r)
    (x : ↥(sph)) (hx : ∀ z : ↥(sph), ConnectedComponents.mk z = ConnectedComponents.mk x →
      z.val ∉ U) : False := by
  have hz := K.two_pi_le_integral_majorant_on hr hFull hReg hInt hU.measurableSet.compl x hx
  have ht := hb.trans_le (flux_le_cost K hr hInt)
  rw [mul_comm (r^2)] at ht
  have h := lt_of_mul_lt_mul_right ht (sq_nonneg _)
  have hsum := integral_add_compl hU.measurableSet hInt
  linarith only [h,hz,hc,hsum]

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
