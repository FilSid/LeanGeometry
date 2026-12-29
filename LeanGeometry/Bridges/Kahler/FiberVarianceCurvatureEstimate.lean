module

public import LeanGeometry.Bridges.Kahler.FiberVariancePullback
import LeanGeometry.Bridges.Kahler.FiberVarianceTransfer

/-! # Weighted fiber variance from curvature

Elliptic regularity provides smooth representatives of the weak adjoint
kernel on a compact fiber. This removes the regularity premise in the
energy, curvature, and ambient pullback estimates.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix MeasureTheory Set
open scoped ContDiff Manifold ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [CompactSpace X] [T2Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- Use a nonnegative pointwise energy with integral bounded by the squared weighted Laplacian. -/
theorem variance_le_of_fiber_energy_bound (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    (S : FunC) (R : X → ℝ) (B : FunC → X → ℝ)
    (hR : Integrable R (hw.measureOfVolume Ω)) (hr : ∀ x, 0 ≤ R x)
    (hB : ∀ u, Integrable (B u) (hw.measureOfVolume Ω)) (hb : ∀ u x, 0 ≤ B u x)
    (hbound : ∀ u, (∫ x, B u x ∂(hw.measureOfVolume Ω)) ≤
      ∫ x, ‖hw.fiberLaplacian Ω u x‖ ^ 2 ∂(hw.measureOfVolume Ω))
    (h : ∀ (u : FunC) x, let e := achart V x
      ‖star (barCoeffs (S ∘ e.val.symm) (e.val x)) ⬝ᵥ hw.chartBarGradient u e (e.val x)‖ ^ 2 ≤
        R x * B u x) :
    let μ := hw.measureOfVolume Ω
    (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤ ∫ x, R x ∂μ :=
  hw.variance_le_of_fiber_energy Ω S R B
    (hw.exists_smooth_ae_of_fiberLaplacian_tests Ω) hR hr hB hb hbound h

/-- A pointwise curvature bound for the differential controls the unnormalized weighted variance. -/
theorem variance_le_of_curvature_slope_bound (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    (S : FunC) (R : X → ℝ)
    (hR : Integrable R (hw.measureOfVolume Ω)) (hr : ∀ x, 0 ≤ R x)
    (hpos : ∀ x, let e := achart V x
      (metricMatrix (ricciVolume Ω) e (e.val x)).PosSemidef)
    (h : ∀ x, let e := achart V x
      ∀ v : V, ‖star (barCoeffs (S ∘ e.val.symm) (e.val x)) ⬝ᵥ v‖ ^ 2 ≤
        R x * (star v ⬝ᵥ (metricMatrix (ricciVolume Ω) e (e.val x) *ᵥ v)).re) :
    let μ := hw.measureOfVolume Ω
    (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤ ∫ x, R x ∂μ :=
  hw.variance_le_of_curvature_test Ω S R
    (hw.exists_smooth_ae_of_fiberLaplacian_tests Ω) hR hr hpos h

variable {ι : Type*} [Fintype ι]

/-- Pull back a positive semidefinite ambient curvature and take the variance of its score. -/
theorem variance_le_of_ambient_curvature_pullback (hw : IsPositiveForm w)
    (Ω : PositiveVolume n X) (S : FunC)
    (P : X → Matrix ι ι ℂ) (J : X → Matrix ι (Fin n) ℂ) (Q : X → ι → ℂ)
    (hR : Integrable (fun x ↦ (star (Q x) ⬝ᵥ (P x *ᵥ Q x)).re) (hw.measureOfVolume Ω))
    (hp : ∀ x, (P x).PosSemidef)
    (hRic : ∀ x, let e := achart V x
      metricMatrix (ricciVolume Ω) e (e.val x) = (J x)ᴴ * P x * J x)
    (hS : ∀ x, let e := achart V x
      barCoeffs (S ∘ e.val.symm) (e.val x) = (J x)ᴴ *ᵥ (P x *ᵥ Q x)) :
    let μ := hw.measureOfVolume Ω
    (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤
      ∫ x, (star (Q x) ⬝ᵥ (P x *ᵥ Q x)).re ∂μ :=
  hw.variance_le_of_pullback_curvature Ω S P J Q
    (hw.exists_smooth_ae_of_fiberLaplacian_tests Ω) hR hp hRic hS

end LeanGeometry.Kahler.IsPositiveForm
