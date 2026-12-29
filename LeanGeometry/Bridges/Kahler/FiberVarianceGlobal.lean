module

public import LeanGeometry.Bridges.Kahler.FiberVarianceBochner
public import LeanGeometry.Bridges.Kahler.FiberVarianceEstimate

/-! # Scalar curvature criterion for the weighted variance

This step uses integration by parts twice. The first tests the
observable and the second integrates the Bochner divergence.
The remaining regularity premise concerns weak solutions of the
adjoint Laplacian. The curvature may be degenerate.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix MeasureTheory Filter Set
open scoped ContDiff Manifold ComplexOrder ComplexConjugate

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [CompactSpace X] [T2Space X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- The Bochner divergence is a global smooth field divergence with
zero integral. Its addition provides an integrable pointwise upper bound. -/
theorem integral_fiberBochner_energy (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    (u : FunC) :
    let B (x : X) := ‖hw.fiberLaplacian Ω u x‖ ^ 2 +
      (fiberDivergenceOn Ω (hw.fiberBochnerField Ω u) x).re
    Integrable B (hw.measureOfVolume Ω) ∧
    (∫ x, B x ∂(hw.measureOfVolume Ω)) =
      ∫ x, ‖hw.fiberLaplacian Ω u x‖ ^ 2 ∂(hw.measureOfVolume Ω) := by
  intro B
  let := hw.measureOfVolume_finite Ω
  have hZ := hw.smooth_fiberBochnerField Ω u
  have hF : Integrable (fun x ↦ ‖hw.fiberLaplacian Ω u x‖ ^ 2) (hw.measureOfVolume Ω) :=
    ((hw.smooth_fiberLaplacian Ω u).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hD : Integrable (fiberDivergenceOn Ω (hw.fiberBochnerField Ω u)) (hw.measureOfVolume Ω) :=
    (hw.smooth_fiberDivergence Ω hZ).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨hF.add hD.re, ?_⟩
  change (∫ x, ‖hw.fiberLaplacian Ω u x‖ ^ 2 +
    RCLike.re (fiberDivergenceOn Ω (hw.fiberBochnerField Ω u) x) ∂(hw.measureOfVolume Ω)) = _
  rw [integral_add hF hD.re, integral_re hD, hw.integral_fiberDivergence Ω hZ,
    RCLike.zero_re, add_zero]

variable [PreconnectedSpace X]

/-- Any nonnegative integrable function bounding the squared slope
of an observable relative to the curvature controls its unnormalized
variance, provided weak adjoint null vectors have smooth representatives. -/
theorem variance_le_of_curvature_test (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    (S : FunC) (R : X → ℝ)
    (hreg : ∀ g : X → ℂ, MemLp g 2 (hw.measureOfVolume Ω) →
      (∀ u, (∫ x, conj (g x) * hw.fiberLaplacian Ω u x ∂(hw.measureOfVolume Ω)) = 0) →
      ∃ u : FunC, g =ᵐ[hw.measureOfVolume Ω] (u : X → ℂ))
    (hR : Integrable R (hw.measureOfVolume Ω)) (hr : ∀ x, 0 ≤ R x)
    (hpos : ∀ x, let e := achart V x
      (metricMatrix (ricciVolume Ω) e (e.val x)).PosSemidef)
    (h : ∀ x, let e := achart V x
      ∀ v : V, ‖star (barCoeffs (S ∘ e.val.symm) (e.val x)) ⬝ᵥ v‖ ^ 2 ≤
        R x * (star v ⬝ᵥ (metricMatrix (ricciVolume Ω) e (e.val x) *ᵥ v)).re) :
    let μ := hw.measureOfVolume Ω
    (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤ ∫ x, R x ∂μ := by
  let B (u : FunC) (x : X) := ‖hw.fiberLaplacian Ω u x‖ ^ 2 +
    (fiberDivergenceOn Ω (hw.fiberBochnerField Ω u) x).re
  have hb (u : FunC) (x : X) :
      let e := achart V x
      let v := hw.chartBarGradient u e (e.val x)
      (star v ⬝ᵥ (metricMatrix (ricciVolume Ω) e (e.val x) *ᵥ v)).re ≤ B u x := by
    let e := achart V x
    have hx : x ∈ e.val.source := mem_chart_source V x
    have ht := hw.fiberBochner_bound Ω u e (e.val.map_source hx)
    dsimp only at ht
    rw [e.val.left_inv hx] at ht
    exact ht
  refine hw.variance_le_of_fiber_energy Ω S R B hreg hR hr
    (fun u ↦ (hw.integral_fiberBochner_energy Ω u).1) ?_
    (fun u ↦ (hw.integral_fiberBochner_energy Ω u).2.le) ?_
  · intro u x
    exact le_trans (Complex.nonneg_iff.mp ((hpos x).dotProduct_mulVec_nonneg _)).1 (hb u x)
  · intro u x
    exact (h x _).trans (mul_le_mul_of_nonneg_left (hb u x) (hr x))

end LeanGeometry.Kahler.IsPositiveForm
