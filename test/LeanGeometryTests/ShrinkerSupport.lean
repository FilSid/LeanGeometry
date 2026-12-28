module

import LeanGeometry.Geometry.Kahler.ConeSupport
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Filter Topology Set Real
open scoped Manifold ContDiff

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [T2Space X]
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯

example {i : X → Y} (hi : IsInducing i)
    {F H : Y → ℝ} (hF : ∀ b : ℝ, IsCompact {y | F y ≤ b})
    (hc : Continuous H) (hr : ∀ y, 0 < H y ↔ y ∈ range i)
    (f ℓ : FunR) (hf : ∀ x, F (i x) = f x) (hl : ∀ x, ℓ x = log (H (i x))) (b : ℝ) :
    let χ := sublevelCutoff f ℓ b
    (∀ j, HasCompactSupport (χ j)) ∧ (∀ j x, χ j x ∈ Icc (0 : ℝ) 1) ∧
    (∀ j x, χ j x ≠ 0 → f x ≤ b + 2) ∧
    (∀ x, f x ≤ b → Tendsto (fun j ↦ χ j x) atTop (𝓝 1)) :=
  sublevelCutoff_properties f ℓ (isCompact_log_sublevel hi hF hc hr hf hl) b

assert_no_sorry LeanGeometry.Kahler.isCompact_log_sublevel
assert_no_sorry LeanGeometry.Kahler.sublevelCutoff_properties
