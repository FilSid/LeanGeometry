module

import LeanGeometry.Geometry.Kahler.FiberVarianceSymmetry
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Matrix
open scoped Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)

example {A : V → Matrix (Fin n) (Fin n) ℂ} {Z : V → V} {z : V}
    (hA : DifferentiableAt ℝ A z) (hZ : DifferentiableAt ℝ Z z) (v : V) :
    wirtingerBar (fun y ↦ A y *ᵥ Z y) z v =
      wirtingerBar A z v *ᵥ Z z + A z *ᵥ wirtingerBar Z z v :=
  wirtingerBar_mulVec hA hZ v

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

example (hw : IsPositiveForm w) (u : FunC) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    let B := barJacobian (hw.chartBarGradient u e) z
    (metricMatrix w e z * B)ᵀ = metricMatrix w e z * B ∧ 0 ≤ (B * Bᵀᴴ).trace :=
  ⟨hw.barGradient_barJacobian_symm u e hz, hw.barGradient_bochner_nonneg u e hz⟩

assert_no_sorry LeanGeometry.Kahler.barJacobian
assert_no_sorry LeanGeometry.Kahler.wirtingerBar_mulVec
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.barGradient_barJacobian_symm
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.barGradient_bochner_nonneg
