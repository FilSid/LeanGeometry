module

public import LeanGeometry.Geometry.Kahler.FiberVarianceKernel
public import LeanGeometry.Geometry.Kahler.FiberVarianceDivergence

/-! # The weighted complex Laplacian of a fiber

The operator is the negative complex divergence of the metric dual
of ∂̄u. Its positive volume is independent of the chosen Kähler metric.
The pointwise product identity gives the energy sign in the weak test.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix Filter
open scoped Manifold ContDiff Topology ComplexConjugate

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

private theorem divergence_congr (L : V → ℝ) {Z W : V → V} {z : V} (h : Z =ᶠ[𝓝 z] W) :
    fiberDivergence L Z z = fiberDivergence L W z := by
  simp only [fiberDivergence, wirtinger, h.fderiv_eq (𝕜 := ℝ), h.self_of_nhds]

private theorem gradient_add (hw : IsPositiveForm w) (u v : FunC) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    hw.chartBarGradient (u + v) e =ᶠ[𝓝 z]
      hw.chartBarGradient u e + hw.chartBarGradient v e := by
  filter_upwards [e.val.open_target.mem_nhds hz] with y hy
  have hu := (smooth_complex_in_chart u e hy).differentiableAt (by simp)
  have hv := (smooth_complex_in_chart v e hy).differentiableAt (by simp)
  simp only [chartBarGradient, Pi.add_apply]
  change _ *ᵥ barCoeffs ((u ∘ e.val.symm) + (v ∘ e.val.symm)) y = _
  rw [barCoeffs_add hu hv, mulVec_add]

private theorem gradient_smul (hw : IsPositiveForm w) (c : ℂ) (u : FunC) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    hw.chartBarGradient (c • u) e =ᶠ[𝓝 z] c • hw.chartBarGradient u e := by
  filter_upwards [e.val.open_target.mem_nhds hz] with y hy
  have hu := (smooth_complex_in_chart u e hy).differentiableAt (by simp)
  simp only [chartBarGradient, Pi.smul_apply]
  change _ *ᵥ barCoeffs (c • (u ∘ e.val.symm)) y = _
  rw [barCoeffs_smul hu, mulVec_smul]

/-- Positive complex Laplacian for a supplied fiber density. -/
@[expose] noncomputable def fiberLaplacian (hw : IsPositiveForm w) (Ω : PositiveVolume n X) :
    FunC →ₗ[ℂ] (X → ℂ) where
  toFun u x :=
    let e := achart V x;
    -fiberDivergence (Real.log ∘ Ω.density e) (hw.chartBarGradient u e) (e.val x)
  map_add' u v := by
    funext x
    dsimp only [Pi.add_apply]
    let e := achart V x
    have hz := e.val.map_source (mem_chart_source V x)
    rw [divergence_congr _ (hw.gradient_add u v e hz), fiberDivergence_add _
      ((hw.chartBarGradient_smooth u e hz).differentiableAt (by simp))
      ((hw.chartBarGradient_smooth v e hz).differentiableAt (by simp)), neg_add]
  map_smul' c u := by
    funext x
    dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    let e := achart V x
    have hz := e.val.map_source (mem_chart_source V x)
    rw [divergence_congr _ (hw.gradient_smul c u e hz), fiberDivergence_smul _
      ((hw.chartBarGradient_smooth u e hz).differentiableAt (by simp)), mul_neg]

/-- Divergence of the conjugate test times its own complex gradient. -/
theorem fiberLaplacian_product (hw : IsPositiveForm w) (Ω : PositiveVolume n X) (u : FunC)
    (x : X) :
    let e := achart V x
    let Z (y : V) := star (u (e.val.symm y)) • hw.chartBarGradient u e y
    (fiberDivergence (Real.log ∘ Ω.density e) Z (e.val x)).re =
      hw.barEnergy u x - (conj (u x) * hw.fiberLaplacian Ω u x).re := by
  intro e Z
  have hx : x ∈ e.val.source := mem_chart_source V x
  have hz := e.val.map_source hx
  have h := fiberDivergence_conj_smul (Real.log ∘ Ω.density e)
    ((smooth_complex_in_chart u e hz).differentiableAt (by simp))
    ((hw.chartBarGradient_smooth u e hz).differentiableAt (by simp))
  change fiberDivergence _ Z _ = _ at h
  rw [h, Function.comp_apply, e.val.left_inv hx]
  change _ = _ - (conj (u x) *
    -fiberDivergence (Real.log ∘ Ω.density e) (hw.chartBarGradient u e) (e.val x)).re
  rw [mul_neg, Complex.neg_re, sub_neg_eq_add, Complex.add_re, add_comm]
  rfl

end LeanGeometry.Kahler.IsPositiveForm
