module

import LeanGeometry.Ilmanen1995.EmbeddedUnitCuts
import Mathlib.Tactic.Ring

/-! # Interior area, multiplicity and embedded cuts from a proper flow -/
namespace LeanGeometry.Ilmanen1995

open Topology Filter Function MeasureTheory Set Huisken1990
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
open ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

-- All cuts and bounds refer to the very same raw approximations.
set_option maxHeartbeats 950000 in
example [Nonempty M]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ z : E, ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball z q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hT : 0 < T) (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0)) :
    let μ := (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x)))
    let C := gaussianBallGrowthConstant * D
    let B (R : ℝ) := (4*Real.pi*(G:ℝ)+96*C)+(18*C)*R^2
    ∃ (σ : ℕ → ℕ) (ν : ℝ → Measure E) (W : Measure (SurfaceVarifoldPoint E))
        (A : Set E) (θ : E → ℝ) (τ : A → SurfacePlane E) (P : ℝ → E → SurfacePlane E)
        (d : ℝ) (Λ : Measure E) (u : ℕ → ℝ) (S : ℕ → ProperImmersedSurfaceSlice M E),
      StrictMono σ ∧ Λ.Regular ∧ d ∈ Icc 0 D ∧ HasIntegralGaussianBlowup μ y T ν W A θ τ P d ∧
      (∀ t < 0, VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (k (σ j)) μ t)
        atTop (ν t)) ∧
      HasGaussianBlowupSelection F (smoothFlowArea F hF) y T (k ∘ σ) u S W (ν (-1)) Λ C B ∧
      (∀ p ∈ (ν (-1)).support, ∀ η > 0, ∃ m : ℕ, 0 < m ∧ θ p = m ∧
        ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop,
          (∀ z ∈ Metric.closedBall p a, Nat.card ↥((S i).position ⁻¹' {z}) ≤ m ∧
            ∀ s ∈ Ioc (0:ℝ) a, (surfaceVarifoldMass (S i).varifold).real (Metric.ball z s) <
              Real.pi*(θ p+η)*s^2) ∧
          (θ p = 1 → IsClosedEmbedding
            (((S i).position ⁻¹' Metric.closedBall p a).domRestrict (S i).position))) ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q,
        HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
        ∀ p ∈ (ν (-1)).support \ Q, θ p = 1 → ∀ δ > 0,
          ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop, ∃ r ∈ Ioo a (a*2),
            (∀ j x, x ∈ ((S i).charts j).source → ‖(S i).position x-p‖ ^ 2 = r ^ 2 →
              fderiv ℝ (fun z ↦ ‖(S i).position ((S i).inverse j z) - p‖ ^ 2) ((S i).charts j x) ≠ 0) ∧
            HasMaterialCutTopology ((S i).position ⁻¹' Metric.closedBall p r)
              ((S i).position ⁻¹' Metric.sphere p r) 1 ∧
            IsClosedEmbedding (((S i).position ⁻¹' Metric.closedBall p r).domRestrict (S i).position) ∧
            ∀ z ∈ Metric.closedBall p r, ∀ s ∈ Ioc (0:ℝ) r,
              (surfaceVarifoldMass (S i).varifold).real (Metric.ball z s) < Real.pi*(1+δ)*s^2 := by
  intro μ C B
  obtain ⟨σ,ν,W,A,θ,τ,P,d,Λ,u,S,hσ,hd,h,hΛ,hV,hS⟩ :=
    exists_integral_blowup_of_slicewise_proper_flow F hF hImm hProper hFlow y hD hInitial hG hT k hp hz
  exact ⟨σ,ν,W,A,θ,τ,P,d,Λ,u,S,hσ,hΛ,hd,h,hV,hS,
    fun _ hp _ hη ↦ h.approximation_interior hS hp hη,h.embedded_material_cuts hS⟩

example (S : ProperImmersedSurfaceSlice M E) {U : Set M} (hU : IsOpen U)
    {y : E} {R : ℝ} (hR : 0 < R) (hc : IsCompact (U ∩ S.position ⁻¹' Metric.closedBall y R))
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    Tendsto (fun r : ℝ ↦ S.area.real (U ∩ S.position ⁻¹' Metric.ball y r) / (Real.pi*r^2))
      (𝓝[>] 0) (𝓝 (Nat.card ↥(U ∩ S.position ⁻¹' {y}) : ℝ)) ∧
    (1-η)*(Real.pi*(Nat.card ↥(U ∩ S.position ⁻¹' {y}) : ℝ)) ≤
      S.area.real (U ∩ S.position ⁻¹' Metric.ball y R) / R^2 +
      (∫ x in U ∩ S.position ⁻¹' Metric.ball y R, ‖S.meanCurvature x‖^2 ∂S.area)/(16*η) :=
  ⟨S.tendsto_normalized_mass_on_open y hU hR hc,local_multiplicity_bound hU hc hR hη hη'⟩

end LeanGeometry.Ilmanen1995
