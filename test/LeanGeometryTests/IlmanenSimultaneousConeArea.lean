module

import LeanGeometry.Ilmanen1995.SimultaneousConeArea
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenSimultaneousConeArea

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

namespace ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : ProperImmersedSurfaceSlice M E} {y : E} (K : S.RadialCoareaKernel y 1)
    [BorelSpace M] [T2Space M]

local notation "J" => Ioo (1:ℝ) 2
local notation "rad" => fun x : M ↦ ‖S.position x-y‖
local notation "shell" => (rad) ⁻¹' J
local notation "outer" => S.position ⁻¹' Metric.closedBall y 2

variable [SecondCountableTopology M] [IsManifold IP ∞ M] [MeasurableSpace E] [BorelSpace E]

example : ∀ᵐ r ∂volume.restrict J, ∀ A Z : Set M, IsCompact A → IsCompact Z → Disjoint A Z →
    S.position ⁻¹' Metric.closedBall y r = A ∪ Z →
    ∀ {ε δ : ℝ}, 0 < ε → ε ≤ 1 → δ ≤ 1 →
    (∫ x in A, ‖S.meanCurvature x‖^2 ∂S.area) ≤ 2*ε^2 →
    (∀ z ∈ Metric.ball y r,
      IntegrableOn (fun x ↦ |⟪K.gradient x,S.position x-z⟫_ℝ| /
        (‖K.gradient x‖ * ‖S.position x-z‖^2)) A (K.exteriorSlice r) ∧
      (∫ x in A, |⟪K.gradient x,S.position x-z⟫_ℝ| /
        (‖K.gradient x‖ * ‖S.position x-z‖^2) ∂K.exteriorSlice r) ≤ 2 * Real.pi + δ) →
    ∀ z ∈ Metric.ball y r, ∀ b > (0:ℝ), dist z y + b ≤ r →
      S.area.real (A ∩ S.position ⁻¹' Metric.ball z b) ≤
        (Real.pi + δ/2 + 6*ε) * b^2 := by
  filter_upwards [K.ae_hasConeAreaBound] with r hr
  intro A Z ha hz hd he ε δ hε hε' hδ hc hi z hzy b hb _
  exact hr A Z ha hz hd he hε hε' hδ hc hi z hzy b hb

assert_no_sorry RadialCoareaKernel.ae_hasConeAreaBound

end ProperImmersedSurfaceSlice
end LeanGeometryTests.IlmanenSimultaneousConeArea
