module

import LeanGeometry.Ilmanen1995.RegularCutCollar
import Mathlib.Util.AssertNoSorry

/-! # Smooth collars on the components of regular material cuts -/

namespace LeanGeometryTests.IlmanenRegularCutCollar

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] {m : ℕ}

example {f : M → ℝ} {s : ℝ}
    (h : HasMaterialCutTopology {x : M | f x ≤ s} {x : M | f x = s} m)
    (hf : ContMDiff IP 𝓘(ℝ, ℝ) ∞ f) (hreg : ∀ x, f x = s → mvfderiv IP f x ≠ 0)
    (c : ConnectedComponents ↥{x : M | f x ≤ s}) :
    ∃ C : CollaredRegion M, C.SigmaBar = materialComponent c :=
  h.exists_collaredRegion_of_regular_sublevel hf hreg c

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace M] [MeasurableSpace E] [BorelSpace E]
    {S : ProperImmersedSurfaceSlice M E} {p : E} {a r : ℝ}
    (h : S.IsCoveringMaterialCut p a r m) (hS : ContMDiff IP 𝓘(ℝ, E) ∞ S.position)
    (c : ConnectedComponents ↥(S.position ⁻¹' Metric.closedBall p r)) :
    ∃ C : CollaredRegion M, C.SigmaBar = materialComponent c :=
  h.exists_collaredRegion_materialComponent hS c

assert_no_sorry HasMaterialCutTopology.exists_collaredRegion_of_regular_sublevel
assert_no_sorry IsCoveringMaterialCut.exists_collaredRegion_materialComponent

end LeanGeometryTests.IlmanenRegularCutCollar
