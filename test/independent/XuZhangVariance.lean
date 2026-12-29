module

import LeanGeometry.Bridges.Kahler.FiberVarianceCurvatureEstimate
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler
open scoped Manifold ContDiff
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {w : ↥(closedForms n X)}
local notation "Vec" => (Fin n → ℂ)
local notation "SmoothR" => C^∞⟮𝓘(ℝ, Vec), X; ℝ⟯

open Matrix MeasureTheory Set
open scoped ComplexOrder
variable [T2Space X] [CompactSpace X] [PreconnectedSpace X]
local notation "SmoothC" => C^∞⟮𝓘(ℝ, Vec), X; 𝓘(ℝ, ℂ), ℂ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    (S : SmoothC) (R : X → ℝ) (B : SmoothC → X → ℝ)
    (hR : Integrable R (hw.measureOfVolume Ω)) (hRp : ∀ x, 0 ≤ R x)
    (hB : ∀ u, Integrable (B u) (hw.measureOfVolume Ω)) (hBp : ∀ u x, 0 ≤ B u x)
    (henergy : ∀ u, (∫ x, B u x ∂(hw.measureOfVolume Ω)) ≤
      ∫ x, ‖hw.fiberLaplacian Ω u x‖ ^ 2 ∂(hw.measureOfVolume Ω))
    (hmixed : ∀ u x, let e := achart Vec x
      ‖star (barCoeffs (S ∘ e.val.symm) (e.val x)) ⬝ᵥ hw.chartBarGradient u e (e.val x)‖ ^ 2 ≤
        R x * B u x) :
    let μ := hw.measureOfVolume Ω
    let avg := (∫ y, S y ∂μ) / (μ.real univ : ℂ)
    (∫ x, ‖S x - avg‖ ^ 2 ∂μ) ≤ ∫ x, R x ∂μ :=
  hw.variance_le_of_fiber_energy_bound Ω S R B hR hRp hB hBp henergy hmixed

example (hw : IsPositiveForm w) (Ω : PositiveVolume n X) (S : SmoothC) (R : X → ℝ)
    (hint : Integrable R (hw.measureOfVolume Ω)) (hr : ∀ x, 0 ≤ R x)
    (hRic : ∀ x, let e := achart Vec x
      (metricMatrix (ricciVolume Ω) e (e.val x)).PosSemidef)
    (hslope : ∀ x, let e := achart Vec x
      ∀ v : Vec, ‖star (barCoeffs (S ∘ e.val.symm) (e.val x)) ⬝ᵥ v‖ ^ 2 ≤
        R x * (star v ⬝ᵥ (metricMatrix (ricciVolume Ω) e (e.val x) *ᵥ v)).re) :
    let μ := hw.measureOfVolume Ω
    let avg := (∫ y, S y ∂μ) / (μ.real univ : ℂ)
    (∫ x, ‖S x - avg‖ ^ 2 ∂μ) ≤ ∫ x, R x ∂μ :=
  hw.variance_le_of_curvature_slope_bound Ω S R hint hr hRic hslope

example {ι : Type*} [Fintype ι] (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    (S : SmoothC) (P : X → Matrix ι ι ℂ) (J : X → Matrix ι (Fin n) ℂ) (Q : X → ι → ℂ)
    (hint : Integrable (fun x ↦ (star (Q x) ⬝ᵥ (P x *ᵥ Q x)).re) (hw.measureOfVolume Ω))
    (hP : ∀ x, (P x).PosSemidef)
    (hRic : ∀ x, let e := achart Vec x
      metricMatrix (ricciVolume Ω) e (e.val x) = (J x)ᴴ * P x * J x)
    (hS : ∀ x, let e := achart Vec x
      barCoeffs (S ∘ e.val.symm) (e.val x) = (J x)ᴴ *ᵥ (P x *ᵥ Q x)) :
    let μ := hw.measureOfVolume Ω
    let avg := (∫ y, S y ∂μ) / (μ.real univ : ℂ)
    (∫ x, ‖S x - avg‖ ^ 2 ∂μ) ≤ ∫ x, (star (Q x) ⬝ᵥ (P x *ᵥ Q x)).re ∂μ :=
  hw.variance_le_of_ambient_curvature_pullback Ω S P J Q hint hP hRic hS

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.variance_le_of_fiber_energy_bound
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.variance_le_of_curvature_slope_bound
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.variance_le_of_ambient_curvature_pullback
