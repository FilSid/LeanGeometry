module

public import LeanGeometry.Bridges.Kahler.FiberVarianceBochner
public import LeanGeometry.Bridges.Kahler.FiberVarianceTransfer

/-! # Compactly supported weighted Kähler tests

The second function has compact support. The first can be any smooth
observable, including the smooth representative of a weak solution.
The same support controls the field in the Bochner formula.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter MeasureTheory
open scoped ContDiff Manifold ComplexConjugate Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

omit [IsManifold 𝓘(ℂ, V) ω X] in
private theorem barGradient_zero (hw : IsPositiveForm w) (u : FunC) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (hx : e.val.symm z ∉ tsupport (u : X → ℂ)) :
    hw.chartBarGradient u e z = 0 := by
  have h : u ∘ e.val.symm =ᶠ[𝓝 z] (0 : V → ℂ) :=
    (notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto (e.val.continuousAt_symm hz)
  have hb : barCoeffs (u ∘ e.val.symm) z = 0 := by
    funext i
    simp [barCoeffs, wirtingerBar, h.fderiv_eq (𝕜 := ℝ)]
  rw [chartBarGradient, hb, Matrix.mulVec_zero]

variable [T2Space X] [SigmaCompactSpace X]

/-- Mixed integration by parts for a smooth test with compact support.
The mixed energy is integrable even without a bound on the first factor at infinity. -/
theorem integral_fiberLaplacian_mul_of_hasCompactSupport (hw : IsPositiveForm w)
    (Ω : PositiveVolume n X) [IsLocallyFiniteMeasure (hw.measureOfVolume Ω)]
    (t u : FunC) (hu : HasCompactSupport (u : X → ℂ)) :
    let μ := hw.measureOfVolume Ω
    let T (x : X) := let e := achart V x
      star (barCoeffs (t ∘ e.val.symm) (e.val x)) ⬝ᵥ hw.chartBarGradient u e (e.val x)
    Integrable T μ ∧ (∫ x, conj (t x) * hw.fiberLaplacian Ω u x ∂μ) = ∫ x, T x ∂μ := by
  intro μ T
  let Z (e : Chart n X) (y : V) := star (t (e.val.symm y)) • hw.chartBarGradient u e y
  have hZ : IsSmoothChartField Z := hw.isSmoothChartField_conj_barGradient t u
  obtain ⟨hD, hd⟩ := hw.integral_fiberDivergence_of_support_subset Ω hZ hu
    (fun e z hz hx ↦ by dsimp only [Z]; rw [hw.barGradient_zero u e hz hx, smul_zero])
  have hF : Integrable (fun x ↦ conj (t x) * hw.fiberLaplacian Ω u x) μ :=
    ((Complex.continuous_conj.comp t.contMDiff.continuous).mul
      (hw.smooth_fiberLaplacian Ω u).continuous).integrable_of_hasCompactSupport
        (hw.hasCompactSupport_fiberLaplacian Ω hu).mul_left
  have he (x : X) : conj (t x) * hw.fiberLaplacian Ω u x + fiberDivergenceOn Ω Z x = T x := by
    let e := achart V x
    have hx : x ∈ e.val.source := mem_chart_source V x
    have hz := e.val.map_source hx
    have h := fiberDivergence_conj_smul (Real.log ∘ Ω.density e)
      ((smooth_complex_in_chart t e hz).differentiableAt (by simp))
      ((hw.chartBarGradient_smooth u e hz).differentiableAt (by simp))
    change fiberDivergenceOn Ω Z x = _ at h
    rw [h, Function.comp_apply, e.val.left_inv hx, ← add_assoc]
    change conj (t x) * -fiberDivergenceOn Ω (hw.chartBarGradient u) x +
      conj (t x) * fiberDivergenceOn Ω (hw.chartBarGradient u) x + _ = _
    rw [mul_neg, neg_add_cancel, zero_add]
  refine ⟨(hF.add hD).congr (Eventually.of_forall he), ?_⟩
  simp_rw [← he]
  rw [integral_add hF hD, hd, add_zero]

/-- The Bochner field vanishes outside the support of the test.
Its divergence therefore contributes zero to the total test energy. -/
theorem integral_fiberBochner_energy_of_hasCompactSupport (hw : IsPositiveForm w)
    (Ω : PositiveVolume n X) [IsLocallyFiniteMeasure (hw.measureOfVolume Ω)]
    (u : FunC) (hu : HasCompactSupport (u : X → ℂ)) :
    let μ := hw.measureOfVolume Ω
    let B (x : X) := ‖hw.fiberLaplacian Ω u x‖ ^ 2 +
      (fiberDivergenceOn Ω (hw.fiberBochnerField Ω u) x).re
    Integrable B μ ∧ (∫ x, B x ∂μ) = ∫ x, ‖hw.fiberLaplacian Ω u x‖ ^ 2 ∂μ := by
  intro μ B
  have hZ := hw.smooth_fiberBochnerField Ω u
  obtain ⟨hD, hd⟩ := hw.integral_fiberDivergence_of_support_subset Ω hZ hu (by
    intro e z hz hx
    simp [fiberBochnerField, barAcceleration, hw.barGradient_zero u e hz hx, wirtingerBar])
  have hF : Integrable (fun x ↦ ‖hw.fiberLaplacian Ω u x‖ ^ 2) μ :=
    ((hw.smooth_fiberLaplacian Ω u).continuous.memLp_of_hasCompactSupport
      (p := 2) (μ := μ) (hw.hasCompactSupport_fiberLaplacian Ω hu)).integrable_norm_rpow
        (by norm_num) (by norm_num) |>.congr (by simp)
  refine ⟨hF.add hD.re, ?_⟩
  change (∫ x, ‖hw.fiberLaplacian Ω u x‖ ^ 2 +
    RCLike.re (fiberDivergenceOn Ω (hw.fiberBochnerField Ω u) x) ∂μ) = _
  rw [integral_add hF hD.re, integral_re hD, hd, RCLike.zero_re, add_zero]

end LeanGeometry.Kahler.IsPositiveForm
