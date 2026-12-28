module

import LeanGeometry.Geometry.Kahler.FiberMaximum
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler Filter Set Topology

variable {Y : Type*} [TopologicalSpace Y] {K R : Set Y} {P : Y → ℝ}

example {Z : Type*} [TopologicalSpace Z] [T3Space Z]
    (hk : IsCompact K) {o : Y} (ho : K ∈ 𝓝 o) (hr : IsOpen R)
    {u : Y → Z} (hu : Continuous u)
    (hsep : ∀ y ∈ K \ interior K, u y = u o → y ∈ R)
    (hp : ContinuousOn P (K ∩ R))
    (hpen : ∀ x ∈ K ∩ R, ∃ Q : Y → ℝ, Continuous Q ∧ (∀ y, 0 ≤ Q y) ∧ Q x = 0 ∧
      (∀ y ∈ K, Q y = 0 → y ∈ R ∧ u y = u x) ∧
      ∀ A : ℝ, ∀ y ∈ interior K ∩ R, ¬IsLocalMax (fun z ↦ P z - A * Q z) y) :
    ∃ D : ℝ, ∀ᶠ y in 𝓝 o, y ∈ R → P y ≤ D := by
  exact boundedAbove_of_fiber_maximum hk ho hr hu hsep hp hpen

assert_no_sorry LeanGeometry.Kahler.boundedAbove_of_fiber_maximum
