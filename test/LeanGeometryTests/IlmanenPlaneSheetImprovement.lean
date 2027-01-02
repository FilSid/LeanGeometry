module

import LeanGeometry.Ilmanen1995.PlaneSheetImprovement
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Linarith

namespace LeanGeometryTests.IlmanenPlaneSheetImprovement

open LeanGeometry.Ilmanen1995
open MeasureTheory Set Metric
open scoped ContDiff Manifold ENNReal
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
assert_no_sorry IsPlaneShrinkerGraphOn.small_normal
assert_no_sorry HasLocalUnitSheets.ae_small_plane_radial_normal
assert_no_sorry HasLocalUnitSheets.plane_selection_of_radial_moment
assert_no_sorry HasLocalUnitSheets.intrinsic_plane_curvature_le
assert_no_sorry HasLocalUnitSheets.improved_intrinsic_plane_curvature_le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : E} {s r ε α c : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {θ : E → ℝ} {A : Set E} {τ : A → SurfacePlane E}
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (ℝ × ℝ) M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T : ℝ} {k t : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {ν Λ : Measure E} [Λ.Regular]
    {C : ℝ} {B : ℝ → ℝ}

/-- The claimed scale may be larger than the sheet radius. After the
loss factor is fixed, the energy tolerance can still be chosen freely. -/
private theorem prescribedScale (hc : HasLocalUnitSheets W θ p s (1/10^14) V)
    (hg : HasSurfaceTangentGraph W A θ τ) (hm : HasMaterialSheetLimits S p s V)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W ν Λ C B)
    (j : Fin m) (hε : ε ∈ Ioc 0 (1/10^14 : ℝ))
    (hsmall : s * (‖p‖ + s) ≤ ε) (hΛ : Λ (closedBall p s) < ENNReal.ofReal (ε^2))
    (hc₀ : 0 < c) (hscale : s = c*r) (hbudget : 137438953472 * ε ≤ c*α)
    (hp : p ∈ (surfaceVarifoldMass (V j)).support) :
    r * supportMaxNormalCurvature (surfaceVarifoldMass (V j)).support p ≤ α := by
  have h := hc.improved_intrinsic_plane_curvature_le hg hm hsel j hε hsmall hΛ p
    ⟨hp, mem_ball_self (div_pos hc.1 (by norm_num))⟩
  apply le_of_mul_le_mul_left _ hc₀
  rw [← mul_assoc, ← hscale]
  exact h.trans hbudget

assert_no_sorry prescribedScale
end LeanGeometryTests.IlmanenPlaneSheetImprovement
