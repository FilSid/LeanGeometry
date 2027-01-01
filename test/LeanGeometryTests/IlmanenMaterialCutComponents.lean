module

import LeanGeometry.Ilmanen1995.MaterialCutComponents
import Mathlib.Util.AssertNoSorry

/-! # Componentwise topology for cuts of arbitrary multiplicity -/

namespace LeanGeometryTests.IlmanenMaterialCutComponents

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X]
    {A B : Set X} {m : ℕ}

example (h : HasMaterialCutTopology A B m) (c : ConnectedComponents A) :
    IsCompact (materialComponent c) :=
  h.isCompact_materialComponent c

example (h : HasMaterialCutTopology A B m) (c : ConnectedComponents A) :
    IsPathConnected (materialComponent c) :=
  h.isPathConnected_materialComponent c

example (h : HasMaterialCutTopology A B m) (c : ConnectedComponents A) :
    IsConnected (materialComponent c ∩ B) :=
  h.isConnected_materialComponent_inter c

variable [T2Space X] [IsManifold 𝓘(ℝ, Plane) ∞ X]

example (h : HasMaterialCutTopology A B m) (c : ConnectedComponents A) :
    materialEulerCharacteristic (materialComponent c) = 1 :=
  h.materialEulerCharacteristic_materialComponent c

example (h : HasMaterialCutTopology A B m) (c : ConnectedComponents A) :
    HasMaterialCutTopology (materialComponent c) (materialComponent c ∩ B) 1 :=
  h.materialComponent_cut c

-- The regular-ball caller retains the full multiplicity m before choosing c.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace X] [MeasurableSpace E] [BorelSpace E]
    {S : ProperImmersedSurfaceSlice X E} {p : E} {a r : ℝ}
    (h : S.IsCoveringMaterialCut p a r m)
    (c : ConnectedComponents ↥(S.position ⁻¹' Metric.closedBall p r)) :
    IsConnected (materialComponent c) ∧ IsCompact (materialComponent c) ∧
      IsConnected (materialComponent c ∩ S.position ⁻¹' Metric.sphere p r) ∧
      materialEulerCharacteristic (materialComponent c) = 1 := by
  have ht := h.2.2.1
  exact ⟨(ht.isPathConnected_materialComponent c).isConnected, ht.isCompact_materialComponent c,
    ht.isConnected_materialComponent_inter c, ht.materialEulerCharacteristic_materialComponent c⟩

assert_no_sorry HasMaterialCutTopology.isCompact_materialComponent
assert_no_sorry HasMaterialCutTopology.isPathConnected_materialComponent
assert_no_sorry HasMaterialCutTopology.isConnected_materialComponent_inter
assert_no_sorry HasMaterialCutTopology.materialEulerCharacteristic_materialComponent
assert_no_sorry HasMaterialCutTopology.materialComponent_cut

end LeanGeometryTests.IlmanenMaterialCutComponents
