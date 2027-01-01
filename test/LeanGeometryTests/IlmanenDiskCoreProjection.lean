module

import LeanGeometry.Ilmanen1995.DiskCoreProjection
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenDiskCoreProjection

open LeanGeometry.Ilmanen1995

open Filter Function Set Topology TauCeti
open scoped InnerProductSpace Manifold ContDiff

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "basis" => Module.Basis.finTwoProd ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E)

example (q : E) (V : Set A.manifold) (z : A.manifold)
    (hz : z ∈ V) (hpos : 0 < ‖A.immersion z - q‖)
    (hmin : ∀ x ∈ V, x ≠ z → ‖A.immersion z - q‖ < ‖A.immersion x - q‖)
    (ho : IsOpen V)
    (hproper : ∀ y ∈ V, ∀ a > 0, IsCompact {x ∈ V | ‖A.immersion x - q‖ ∈ Icc a ‖A.immersion y - q‖})
    (hheight : ∀ x ∈ V, A.annularNormalHeight q x ≤ ‖A.immersion z - q‖ +
      (‖A.immersion x - q‖ - ‖A.immersion z - q‖) / 4)
    (hcurv : ∀ x ∈ V, let i := A.chosenIdx x
      Real.sqrt (chartSecondFundamentalSq (A.G i) basis (A.sheetChart i x)) *
        ‖A.immersion x - q‖ ≤ 1 / 1000000)
    (P : Submodule ℝ E) (hP : Pᗮ = TauCeti.normalSubspace IP A.immersion z) :
    let K := {x ∈ V | ‖A.immersion x - q‖ ≤ 32 * ‖A.immersion z - q‖}
    InjOn A.immersion K := by
  intro K
  obtain ⟨hi, _⟩ := A.disk_core_projection q V z hz hpos hmin ho hproper hheight hcurv P hP
  intro x hx y hy hxy
  exact hi hx hy (congrArg P.starProjection hxy)

assert_no_sorry injOn_of_inward_lifts
assert_no_sorry core_radial_speed
assert_no_sorry EmbeddedShrinkerChartAtlas.disk_tangent_tilt
assert_no_sorry EmbeddedShrinkerChartAtlas.projection_zero_at_min
assert_no_sorry EmbeddedShrinkerChartAtlas.projection_local
assert_no_sorry EmbeddedShrinkerChartAtlas.inward_projection_lift
assert_no_sorry EmbeddedShrinkerChartAtlas.disk_core_projection

end LeanGeometryTests.IlmanenDiskCoreProjection
