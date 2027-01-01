module

import LeanGeometry.MeanCurvatureFlow.IntegralCurvature
import Mathlib.Util.AssertNoSorry

/-! # Client and edge-case tests for Ilmanen (1995), Theorem 4 (unrestricted genus) -/

namespace LeanGeometryTests.IlmanenTheorem4

open Filter Function MeasureTheory Set TopologicalSpace LeanGeometry.Ilmanen1995
open scoped ContDiff ENNReal Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

-- 1. Verify why extended genus `ℕ∞ → ℝ≥0∞ → EReal` is mandatory rather than `.toNat`.
example :
    (((⊤ : ℕ∞).toNat : ℝ) / 2) = 0 ∧
    ENNReal.ofReal (4 * Real.pi) * ((⊤ : ℕ∞) : ℝ≥0∞) = ⊤ ∧
    ((4 * Real.pi : ℝ) : EReal) * (((⊤ : ℕ∞) : ℝ≥0∞) : EReal) = ⊤ :=
  infinite_twiceCappedGenus_toNat_truncation

section ClientTests

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]
  (F : ℝ × M → E) {T : ℝ}
  (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
  (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
  (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s, x)))
  (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
    (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)

-- 2. Unrestricted global-genus Theorem 4 (equation (11)) for ALL ε > 0,
--    including ε ∈ (0, 1), ε = 1, and ε > 1, with NO genus hypothesis on M.
example (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0, x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {t r : ℝ} (hr : 0 < r) (hTime : 0 ≤ t - r ^ 2) (ht : t ≤ T) :
    let g2 : ℕ∞ := materialTwiceCappedGenus ∞ (univ : Set M)
    let L := smoothFlowBallLIntegral F hF y r
    let energyENNReal : ℝ≥0∞ := (ENNReal.ofReal (r ^ 2))⁻¹ * ∫⁻ s in Ico (t - r ^ 2) t, L s
    energyENNReal ≤
      ENNReal.ofReal (4 * Real.pi) * (g2 : ℝ≥0∞) + ENNReal.ofReal (integralCurvatureConstant * D) ∧
    (∀ ε : ℝ, 0 < ε →
      ((1 - ε : ℝ) : EReal) * (energyENNReal : EReal) ≤
        ((4 * Real.pi : ℝ) : EReal) * ((g2 : ℝ≥0∞) : EReal) +
          ((integralCurvatureConstant * D / ε : ℝ) : EReal)) := by
  have h := unrestricted_integral_curvature_of_slicewise_proper_flow F hF hImm hProper hFlow y hD
    hInitial hr hTime ht
  exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩

-- 3. Infinite global genus (`materialTwiceCappedGenus ∞ univ = ⊤`) with finite
--    local cylinder genus (`G : ℕ`): still yields a FINITE real Bochner integral
--    estimate on `B_r(y) × [t - r², t)`.
example (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0, x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (_hInfGlobal : materialTwiceCappedGenus ∞ (univ : Set M) = ⊤)
    {t r : ℝ} (hr : 0 < r) (hTime : 0 ≤ t - r ^ 2) (ht : t ≤ T)
    {G : ℕ}
    (hLocalGenus : ∀ s ∈ Ico (t - r ^ 2) t,
      materialTwiceCappedGenus ∞ ((fun x ↦ F (s, x)) ⁻¹' Metric.ball y (2 * r)) ≤ (G : ℕ∞))
    {ε : ℝ} (hε : 0 < ε) :
    let A := smoothFlowBallEnergy F hF y r
    IntervalIntegrable A volume (t - r ^ 2) t ∧
      (1 - ε) * ((r ^ 2)⁻¹ * ∫ s in (t - r ^ 2)..t, A s) ≤
        8 * Real.pi * ((G : ℝ) / 2) + integralCurvatureConstant * D / ε := by
  have h := local_integral_curvature_of_slicewise_proper_flow F hF hImm hProper hFlow y hD
    hInitial hr hTime ht hLocalGenus
  exact ⟨h.1, h.2.2.2.2 ε hε⟩

-- 4. Global equation (6) hypothesis across every spacetime cylinder `B_r(y) × [t - r², t)`.
example {D : ℝ} (hD : 0 ≤ D)
    (hSix : ∀ center : E, ∀ q > 0,
      (∫⁻ z in Metric.ball center q, (Nat.card ↥((fun x ↦ F (0, x)) ⁻¹' {z}) : ℝ≥0∞) ∂μHE[2]) ≤
        ENNReal.ofReal (D * Real.pi * q ^ 2))
    (y : E) {t r ε : ℝ} (hr : 0 < r) (hTime : 0 ≤ t - r ^ 2) (ht : t ≤ T) (hε : 0 < ε) :
    let g2 : ℕ∞ := materialTwiceCappedGenus ∞ (univ : Set M)
    let L := smoothFlowBallLIntegral F hF y r
    let energyENNReal : ℝ≥0∞ := (ENNReal.ofReal (r ^ 2))⁻¹ * ∫⁻ s in Ico (t - r ^ 2) t, L s
    ((1 - ε : ℝ) : EReal) * (energyENNReal : EReal) ≤
      ((4 * Real.pi : ℝ) : EReal) * ((g2 : ℝ≥0∞) : EReal) +
        ((integralCurvatureConstant * D / ε : ℝ) : EReal) :=
  (unrestricted_integral_curvature_of_global_area_ratio F hF hImm hProper hFlow hD hSix y
    hr hTime ht).2.1 ε hε

end ClientTests

-- 5. Concrete empty smooth 2-manifold (`↥(⊥ : Opens Plane)`, `g2 = 0`, `D = 0`).
private abbrev EmptySurface : Type := ↥(⊥ : Opens Plane)

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (y : E) {T t r ε : ℝ} (hr : 0 < r) (hTime : 0 ≤ t - r ^ 2) (ht : t ≤ T) (hε : 0 < ε) :
    let F : ℝ × EmptySurface → E := fun q ↦ False.elim q.2.property
    have hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ) :=
      fun q _ ↦ False.elim q.2.property
    let g2 : ℕ∞ := materialTwiceCappedGenus ∞ (univ : Set EmptySurface)
    let energyENNReal : ℝ≥0∞ :=
      (ENNReal.ofReal (r ^ 2))⁻¹ * ∫⁻ s in Ico (t - r ^ 2) t, smoothFlowBallLIntegral F hF y r s
    ((1 - ε : ℝ) : EReal) * (energyENNReal : EReal) ≤
      ((4 * Real.pi : ℝ) : EReal) * ((g2 : ℝ≥0∞) : EReal) +
        ((integralCurvatureConstant * 0 / ε : ℝ) : EReal) := by
  intro F hF
  let : IsEmpty EmptySurface := ⟨fun x ↦ x.property⟩
  refine (unrestricted_integral_curvature_of_slicewise_proper_flow F hF
    (fun _ _ x ↦ False.elim x.property)
    (fun _ _ ↦ Continuous.isProperMap ⟨fun _ _ ↦ isOpen_discrete _⟩)
    (fun _ _ x ↦ False.elim x.property)
    y le_rfl (fun _ _ ↦ by simp [Measure.eq_zero_of_isEmpty (smoothFlowArea F hF 0)])
    hr hTime ht).2.2.2.2.1 ε hε

assert_no_sorry unrestricted_integral_curvature_of_slicewise_proper_flow
assert_no_sorry unrestricted_cylinder_integral_curvature_of_slicewise_proper_flow
assert_no_sorry local_integral_curvature_of_slicewise_proper_flow
assert_no_sorry unrestricted_integral_curvature_of_global_area_ratio

end LeanGeometryTests.IlmanenTheorem4
