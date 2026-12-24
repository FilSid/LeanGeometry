module

import LeanGeometry.Ilmanen1995.SlicewiseArea
import LeanGeometry.Ilmanen1995.SlicewiseIntegralCurvature

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Huisken1990
open scoped ContDiff ENNReal Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]

-- Properness is per slice. Smoothness holds on the half-open domain
-- and the velocity equation is used only in its interior.
variable
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))

include hImm hProper

example {s : ℝ} (hs : s ∈ Ico 0 T) :
    let X (x : M) := F (s,x)
    let θ (z : E) := (Nat.card ↥(X ⁻¹' {z}) : ℝ≥0∞)
    (∀ z : E, (X ⁻¹' {z}).Finite) ∧ Measurable θ ∧
    ∀ B : Set E, MeasurableSet B →
      smoothFlowArea F hF s (X ⁻¹' B) = ∫⁻ z in B, θ z ∂μHE[2] :=
  smoothFlowArea_eq_lintegral_fiber_card F hF hs (hImm s hs) (hProper s hs)

include hFlow hD hInitial

example {a b τ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hτ : b < τ) (hbT : b < T) :
    let H (s : ℝ) (x : M) := materialImmersionMeanCurvature (fun w ↦ F (s,w)) x
    let μ := smoothFlowArea F hF
    let w (s : ℝ) (x : M) := backwardGaussian 0 τ (F (s,x)-y) s
    (∫⁻ x, ENNReal.ofReal (backwardGaussian 2 τ (F (b,x)-y) b) ∂μ b) ≤ ENNReal.ofReal D ∧
    (∫⁻ x, ENNReal.ofReal (w b x) ∂μ b) +
      (∫⁻ s in Ioc a b, ∫⁻ x, ENNReal.ofReal (w s x * ‖H s x‖ ^ 2 / 2) ∂μ s) ≤
        ENNReal.ofReal (4 * Real.pi * (τ-a) * D) :=
  gaussian_mass_and_dissipation_of_slicewise_proper_flow F hF hImm ha hab hτ hbT
    hProper hFlow y hD hInitial

example {t r : ℝ} (hr : 0 < r) (hTime : 0 ≤ t - r ^ 2) (ht : t ≤ T) :
    let H (s : ℝ) (x : M) := materialImmersionMeanCurvature (fun w ↦ F (s,w)) x
    let μ := smoothFlowArea F hF
    (∀ s ∈ Ico 0 T, ∀ R > 0, μ s ((fun x ↦ F (s,x)) ⁻¹' Metric.ball y R) ≤
      ENNReal.ofReal (gaussianBallGrowthConstant * D * R^2)) ∧
    ∀ R ∈ Ioc 0 (2*r), (∫⁻ s in Ico (t-r^2) t, ∫⁻ x in (fun z ↦ F (s,z)) ⁻¹' Metric.ball y R,
      ENNReal.ofReal (‖H s x‖ ^ 2) ∂μ s) ≤ ENNReal.ofReal (16 * Real.pi * Real.exp 1 * D * r^2) :=
  area_and_meanCurvature_of_slicewise_proper_flow F hF hImm hProper hFlow y hD hInitial hr hTime ht

variable (hGenus : materialTwiceCappedGenus ∞ (univ : Set M) ≠ ⊤)
include hGenus

example {t r : ℝ} (hr : 0 < r) (hTime : 0 ≤ t - r ^ 2) (ht : t ≤ T) :
    let g : ℝ := ((materialTwiceCappedGenus ∞ (univ : Set M)).toNat : ℝ) / 2
    let A := smoothFlowBallEnergy F hF y r
    let energy := (r^2)⁻¹ * (∫ s in (t-r^2)..t, A s)
    IntervalIntegrable A volume (t-r^2) t ∧
      energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D ∧
      ∀ ε > 0, (1-ε) * energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D / ε :=
  integral_curvature_of_slicewise_proper_flow F hF hImm hProper hFlow y hD hInitial hGenus
    hr hTime ht

-- Both ends of the flow interval, with the paper's all-ε estimate.
example {r : ℝ} (hr : 0 < r) (hT : T = r^2) {ε : ℝ} (hε : 0 < ε) :
    (1-ε) * ((r^2)⁻¹ * ∫ s in (0:ℝ)..T, smoothFlowBallEnergy F hF y r s) ≤
      8 * Real.pi * (((materialTwiceCappedGenus ∞ (univ : Set M)).toNat : ℝ) / 2) +
        integralCurvatureConstant * D / ε := by
  have he : T-r^2 = 0 := sub_eq_zero.mpr hT
  simpa only [he] using (integral_curvature_of_slicewise_proper_flow F hF hImm hProper hFlow y
    hD hInitial hGenus hr he.ge le_rfl).2.2 ε hε

-- Use the global form of (6), with material multiplicity in Hausdorff
-- area, instead of a separately supplied bound on the Gram integral.
omit hInitial in
example
    (hSix : ∀ center : E, ∀ q > 0,
      (∫⁻ z in Metric.ball center q, (Nat.card ↥((fun x ↦ F (0,x)) ⁻¹' {z}) : ℝ≥0∞) ∂μHE[2]) ≤
        ENNReal.ofReal (D * Real.pi * q ^ 2))
    {t r ε : ℝ} (hr : 0 < r) (hTime : 0 ≤ t - r ^ 2) (ht : t ≤ T) (hε : 0 < ε) :
    (1-ε) * ((r^2)⁻¹ * ∫ s in (t-r^2)..t, smoothFlowBallEnergy F hF y r s) ≤
      8 * Real.pi * (((materialTwiceCappedGenus ∞ (univ : Set M)).toNat : ℝ) / 2) +
        integralCurvatureConstant * D / ε := by
  have h₀ : (0:ℝ) ∈ Ico 0 T :=
    ⟨le_rfl,(hTime.trans_lt (sub_lt_self t (sq_pos_of_pos hr))).trans_le ht⟩
  have hArea := (smoothFlowArea_eq_lintegral_fiber_card F hF h₀ (hImm 0 h₀) (hProper 0 h₀)).2.2
  refine (integral_curvature_of_slicewise_proper_flow F hF hImm hProper hFlow y hD ?_ hGenus
    hr hTime ht).2.2 ε hε
  exact fun q hq ↦ (hArea _ Metric.isOpen_ball.measurableSet).trans_le (hSix y q hq)

end LeanGeometry.Ilmanen1995
