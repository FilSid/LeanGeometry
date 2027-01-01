module

import LeanGeometry.Ilmanen1995.RegularCutFiniteCW
import Mathlib.Util.AssertNoSorry

/-! # Finite CW type and Euler characteristic in the regular cut disk criterion -/

namespace LeanGeometryTests.IlmanenRegularCutFiniteCW

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice TauCeti

example (X : Type*) [TopologicalSpace X] [FiniteCWType X] :
    materialEulerCharacteristic X = eulerChar X :=
  materialEulerCharacteristic_eq_eulerChar X

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : ProperImmersedSurfaceSlice M E} {p : E} {a r : ℝ} {m : ℕ}

example (hr : 0 ≤ r)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x - p‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - p‖ ^ 2) (S.charts j x) ≠ 0)
    (c : ConnectedComponents ↥(S.position ⁻¹' Metric.closedBall p r)) :
    FiniteCWType ↥(materialComponent c) :=
  finiteCWType_materialComponent_of_regular_ball hr hReg c

-- A core identified with one actual cut component inherits both topological
-- hypotheses of the disk recognition theorem from the component Euler computation.
example [MeasurableSpace E] [BorelSpace E] (hk : S.IsCoveringMaterialCut p a r m)
    (c : ConnectedComponents ↥(S.position ⁻¹' Metric.closedBall p r))
    {K : Set M} (hK : K = materialComponent c)
    (hχ : materialEulerCharacteristic ↥(materialComponent c) = 1) :
    ∃ h : FiniteCWType ↥K, @eulerChar ↥K _ h = 1 := by
  subst K
  have h := hk.finiteCWType_materialComponent c
  exact ⟨h, (materialEulerCharacteristic_eq_eulerChar _).symm.trans hχ⟩

assert_no_sorry materialEulerCharacteristic_eq_eulerChar
assert_no_sorry finiteCWType_materialComponent_of_regular_ball
assert_no_sorry IsCoveringMaterialCut.finiteCWType_materialComponent

end LeanGeometryTests.IlmanenRegularCutFiniteCW
