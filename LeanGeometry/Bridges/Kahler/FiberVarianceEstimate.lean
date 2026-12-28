module

public import LeanGeometry.Bridges.Kahler.FiberVarianceIBP
public import LeanGeometry.Geometry.Kahler.FiberVarianceBound

/-! # The scalar variance test on a compact fiber

A pointwise estimate by the product of a prescribed curvature cost
and a test energy integrates by Cauchy. The weighted Laplacian
supplies the boundary-free test operator and its positive energy
identity. The inputs still required are the weak kernel regularity
and the estimate on the integrated test energy.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA MeasureTheory Filter Set
open scoped Manifold ContDiff ComplexConjugate

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [CompactSpace X] [T2Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- The curvature cost is integrated against the same volume that
defines the test operator. The observable need not be real-valued. -/
theorem variance_le_of_fiber_energy (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    (S : FunC) (R : X → ℝ) (B : FunC → X → ℝ)
    (hreg : ∀ g : X → ℂ, MemLp g 2 (hw.measureOfVolume Ω) →
      (∀ u, (∫ x, conj (g x) * hw.fiberLaplacian Ω u x ∂(hw.measureOfVolume Ω)) = 0) →
      ∃ u : FunC, g =ᵐ[hw.measureOfVolume Ω] (u : X → ℂ))
    (hR : Integrable R (hw.measureOfVolume Ω)) (hr : ∀ x, 0 ≤ R x)
    (hB : ∀ u, Integrable (B u) (hw.measureOfVolume Ω)) (hb : ∀ u x, 0 ≤ B u x)
    (hbound : ∀ u, (∫ x, B u x ∂(hw.measureOfVolume Ω)) ≤
      ∫ x, ‖hw.fiberLaplacian Ω u x‖ ^ 2 ∂(hw.measureOfVolume Ω))
    (h : ∀ (u : FunC) x, let e := achart V x
      ‖star (barCoeffs (S ∘ e.val.symm) (e.val x)) ⬝ᵥ hw.chartBarGradient u e (e.val x)‖ ^ 2 ≤
        R x * B u x) :
    let μ := hw.measureOfVolume Ω
    (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤ ∫ x, R x ∂μ := by
  intro μ
  let : IsFiniteMeasure μ := hw.measureOfVolume_finite Ω
  let : μ.IsOpenPosMeasure := hw.measureOfVolume_isOpenPosMeasure Ω
  have hS : MemLp (S : X → ℂ) 2 μ :=
    S.contMDiff.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp : 0 ≤ ∫ x, R x ∂μ := integral_nonneg hr
  refine hw.complex_fiber_variance_le_of_regular_kernel hS (hw.fiberLaplacian Ω)
    (hw.memLp_fiberLaplacian Ω) hreg (hw.integral_fiberLaplacian_self Ω) hp ?_
  intro u
  rw [hw.integral_fiberLaplacian_mul Ω S u]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hbound u) hp)
  exact norm_integral_sq_le_mul_of_ae hR (hB u) (Eventually.of_forall hr)
    (Eventually.of_forall (hb u)) (Eventually.of_forall (h u))

end LeanGeometry.Kahler.IsPositiveForm
