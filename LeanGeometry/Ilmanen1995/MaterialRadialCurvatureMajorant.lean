module

public import LeanGeometry.Ilmanen1995.NormalizedRadialCoarea
public import LeanGeometry.Ilmanen1995.MaterialSliceCurvature
public import LeanGeometry.Ilmanen1995.RadialParametrizedCurvature
import LeanGeometry.Ilmanen1995.MaterialTranslation
import Mathlib.Tactic.FinCases

/-! # A measurable curvature majorant on the actual material spheres -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "std" => Module.Basis.finTwoProd ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (S : ProperImmersedSurfaceSlice M E) (y : E)

/-- The nonnegative weighted boundary curvature majorant given by (13).
It is extended by zero when the native radial gradient vanishes. -/
@[expose] public noncomputable def radialCurvatureMajorant (G : M → E) (x : M) : ℝ :=
  (Real.sqrt (S.secondFundamentalSq x) + ‖S.position x-y‖⁻¹) / ‖G x‖

omit [BorelSpace M] in
public theorem radialCurvatureMajorant_nonneg (G : M → E) (x : M) :
    0 ≤ S.radialCurvatureMajorant y G x := by
  unfold radialCurvatureMajorant
  positivity

public theorem measurable_radialCurvatureMajorant {G : M → E} (hG : Continuous G) :
    Measurable (S.radialCurvatureMajorant y G) :=
  (S.continuous_secondFundamentalSq.measurable.sqrt.add
    (S.proper.continuous.sub continuous_const).norm.measurable.inv).div hG.norm.measurable

omit [BorelSpace M] in
/-- Multiplying by the coarea factor cancels the majorant denominator at
regular points. At critical points the same inequality follows from
nonnegativity, so this majorant works before taking any exceptional set. -/
public theorem ofReal_radialCurvatureMajorant_mul_gradient_le (G : M → E) (x : M) :
    ENNReal.ofReal (S.radialCurvatureMajorant y G x) * ENNReal.ofReal ‖G x‖ ≤
      ENNReal.ofReal (Real.sqrt (S.secondFundamentalSq x) + ‖S.position x-y‖⁻¹) := by
  rw [← ENNReal.ofReal_mul (S.radialCurvatureMajorant_nonneg y G x)]
  by_cases h : ‖G x‖ = 0
  · simp [h]
  · rw [radialCurvatureMajorant, div_mul_cancel₀ _ h]

omit [BorelSpace M] in
/-- The extended majorant is continuous on any regular material radius
level outside the unit ball, where both its denominators are nonzero. -/
public theorem continuousOn_radialCurvatureMajorant {G : M → E}
    (hG : Continuous G) {K : Set M} (hRad : ∀ x ∈ K, ‖S.position x-y‖ ≠ 0)
    (hReg : ∀ x ∈ K, G x ≠ 0) :
    ContinuousOn (S.radialCurvatureMajorant y G) K := by
  unfold radialCurvatureMajorant
  apply (S.continuous_secondFundamentalSq.sqrt.continuousOn.add
    ((S.proper.continuous.sub continuous_const).norm.continuousOn.inv₀ hRad)).div
      hG.norm.continuousOn (fun x hx ↦ norm_ne_zero_iff.mpr (hReg x hx))

omit [BorelSpace M] in
private theorem frame_eq_std : (![(1,0),(0,1)] : Fin 2 → Plane) = ⇑std := by
  funext i
  fin_cases i <;> simp

omit [BorelSpace M] [FiniteDimensional ℝ E] in
private theorem injective_chartDerivative {j : ℕ} {z : Plane} (hz : z ∈ (S.charts j).target) :
    Injective (fderiv ℝ (S.position ∘ S.inverse j) z) := by
  exact LinearMap.injective_of_linearIndependent (f := (fderiv ℝ (S.position ∘ S.inverse j) z).toLinearMap)
    (by rw [frame_eq_std, (Module.Basis.finTwoProd ℝ).span_eq]) (S.frameIndependent j z hz)

omit [BorelSpace M] [FiniteDimensional ℝ E] in
private theorem norm_curveCurvatureVector_eventuallyEq_sub {γ δ : ℝ → E} {s : ℝ}
    (h : γ =ᶠ[𝓝 s] fun t ↦ δ t-y) :
    curveCurvatureVector γ s = curveCurvatureVector δ s := by
  have hD : deriv γ =ᶠ[𝓝 s] deriv δ := h.eventually_nhds.mono fun t ht ↦ by
    rw [(show γ =ᶠ[𝓝 t] (fun u ↦ δ u-y) from ht).deriv_eq, deriv_sub_const]
  have hT : (fun t ↦ NormedSpace.normalize (deriv γ t)) =ᶠ[𝓝 s]
      (fun t ↦ NormedSpace.normalize (deriv δ t)) :=
    hD.mono fun _ ht ↦ congrArg NormedSpace.normalize ht
  rw [curveCurvatureVector, curveCurvatureVector, hD.eq_of_nhds, hT.deriv_eq]

omit [BorelSpace M] in
/-- Ilmanen's radial boundary estimate in the actual cursor chart. The
gradient is the chart expression of the smoothed radius, which agrees
locally with the real radius above one. Both the gradient and the
second fundamental form are computed at the same material point. -/
public theorem norm_curveCurvatureVector_le_radialCurvatureMajorant
    (G : M → E)
    (hG : ∀ i z, z ∈ (S.charts i).target →
      G (S.inverse i z) = Huisken1990.chartGradient (S.position ∘ S.inverse i) std
        (fun w ↦ smoothAnnularRadius (S.position (S.inverse i w)-y)) z)
    {i : ℕ} {x : M} (hx : x ∈ (S.charts i).source) (hRadius : 1 < ‖S.position x-y‖)
    (hReg : fderiv ℝ (fun w ↦ ‖S.position (S.inverse i w)-y‖ ^ 2) (S.charts i x) ≠ 0)
    {ψ : ℝ → Plane} {γ : ℝ → E} {s : ℝ} (hψ : ContDiffAt ℝ 2 ψ s)
    (hAt : ψ s = S.charts i x)
    (hPath : (fun t ↦ S.position (S.inverse i (ψ t))) =ᶠ[𝓝 s] γ)
    (hSphere : ∀ᶠ t in 𝓝 s, ‖γ t-y‖ = ‖S.position x-y‖)
    (hSpeed : deriv γ s ≠ 0) :
    ‖curveCurvatureVector γ s‖ ≤ S.radialCurvatureMajorant y G x := by
  let X := S.position ∘ S.inverse i
  let Y := fun z ↦ X z-y
  let z := S.charts i x
  have hz := (S.charts i).map_source hx
  have hInv : S.inverse i z = x := (S.inverse_eq i hz).trans ((S.charts i).left_inv hx)
  have hYz : Y z = S.position x-y := by dsimp [Y,X]; rw [hInv]
  have hC : ContDiffAt ℝ 2 Y z :=
    (((S.smooth i).sub contDiffOn_const).contDiffAt ((S.charts i).open_target.mem_nhds hz))
  have hY₁ := hC.differentiableAt (by decide)
  have hImm : Injective (fderiv ℝ Y z) := by
    change Injective (fderiv ℝ (fun w ↦ X w-y) z)
    rw [fderiv_sub_const]
    exact S.injective_chartDerivative hz
  have hY : Y z ≠ 0 := by
    rw [hYz]
    exact norm_pos_iff.mp (zero_lt_one.trans hRadius)
  have hDerNorm : fderiv ℝ (fun w ↦ ‖Y w‖) z ≠ 0 := by
    intro h
    apply hReg
    change fderiv ℝ (fun w ↦ ‖Y w‖ ^ 2) z = 0
    rw [((hY₁.norm ℝ hY).hasFDerivAt.pow 2).fderiv,h,smul_zero]
  have hRadZ : 1 < ‖Y z‖ := by rw [hYz]; exact hRadius
  have hNear : (fun w ↦ smoothAnnularRadius (Y w)) =ᶠ[𝓝 z] fun w ↦ ‖Y w‖ :=
    ((hC.continuousAt.norm).eventually (Ioi_mem_nhds hRadZ)).mono
      fun w hw ↦ smoothAnnularRadius_eq_norm _ (show 1 ≤ ‖Y w‖ from hw.le)
  have hChart : G x = Huisken1990.chartGradient Y std (fun w ↦ ‖Y w‖) z := by
    have he := hG i z hz
    rw [hInv] at he
    change G x = Huisken1990.chartGradient X std (fun w ↦ smoothAnnularRadius (Y w)) z at he
    unfold Huisken1990.chartGradient at he ⊢
    rw [hNear.fderiv_eq (𝕜 := ℝ)] at he
    simpa only [Y, fderiv_sub_const] using he
  have hGradNZ : G x ≠ 0 := by
    intro h0
    apply hDerNorm
    apply ContinuousLinearMap.ext
    intro v
    have hPair := (Huisken1990.chartGradient_spec_basis std Y (fun w ↦ ‖Y w‖) z hImm).2 v
    rw [← hChart,h0,inner_zero_left] at hPair
    exact hPair.symm
  have hPath' : Y ∘ ψ =ᶠ[𝓝 s] fun t ↦ γ t-y := hPath.mono fun t ht ↦ congrArg (fun a : E ↦ a-y) ht
  have hSphere' : ∀ᶠ t in 𝓝 s, ‖(Y ∘ ψ) t‖ = ‖Y (ψ s)‖ := by
    rw [hAt,hYz]
    exact hPath'.mp (hSphere.mono fun t hs ht ↦ congrArg norm ht |>.trans hs)
  have hSpeed' : deriv (Y ∘ ψ) s ≠ 0 := by
    rw [hPath'.deriv_eq,deriv_sub_const]
    exact hSpeed
  have hh := radial_parametrized_boundary_curvature_le_chartSecondFundamental std
    (hAt.symm ▸ hC) hψ (hAt.symm ▸ hY) (hAt.symm ▸ hImm) (hAt.symm ▸ hDerNorm)
    hSphere' hSpeed'
  rw [hAt,← hChart,hYz,norm_curveCurvatureVector_eventuallyEq_sub y hPath'] at hh
  have hA : chartSecondFundamentalSq Y std z = S.secondFundamentalSq x := by
    change chartSecondFundamentalSq (fun w ↦ X w-y) std z = _
    rw [chartSecondFundamentalSq_sub_const, S.secondFundamentalSq_eq_chart hx]
  rw [hA] at hh
  apply (le_div_iff₀ (norm_pos_iff.mpr hGradNZ)).mpr
  rw [mul_comm]
  exact hh

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
