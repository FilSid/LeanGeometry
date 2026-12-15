module

import all LeanGeometry.Ilmanen1995.GaussianTestCorrection
import all LeanGeometry.Ilmanen1995.SlicewiseGaussianFlux
import all LeanGeometry.Ilmanen1995.WeakShrinkerRadialMonotonicity
import all LeanGeometry.Ilmanen1995.SlicewiseGaussianVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # First variation for a signed perturbation on a single slice -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Huisken1990
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem GaussianAdmissible.slice_estimate
    {f : E → ℝ} {c K ε : ℝ} (h : GaussianAdmissible f c K ε)
    (S : ProperImmersedSurfaceSlice M E) (y : E) {T s : ℝ} (hs : s < T)
    (hfinite : (∫⁻ x, ENNReal.ofReal (backwardGaussian 2 T (S.position x-y) s / (T-s))
      ∂S.area) < ⊤) :
    let z (x : M) := S.position x-y
    let w (x : M) := backwardGaussian 2 T (z x) s
    let v (x : M) := S.meanCurvature x
    let r (x : M) := v x + (2*(T-s))⁻¹ • (z x - (S.tangentPlane x).val (z x))
    ENNReal.ofReal (K-ε) * (∫⁻ x, ENNReal.ofReal (w x / (T-s)) ∂S.area) +
      (∫⁻ x, ENNReal.ofReal (w x * ‖r x‖^2) ∂S.area) ≤
        ∫⁻ x, ENNReal.ofReal (w x * perturbedLoss f c K (T-s) (z x) (v x)) ∂S.area := by
  intro z w v r
  let B (x : M) := w x / (T-s)
  let G (x : M) := w x * perturbedLoss f c K (T-s) (z x) (v x)
  let L (x : M) := w x * gaussianParticleLoss (T-s) (z x) (v x)
  by_cases htop : (∫⁻ x, ENNReal.ofReal (G x) ∂S.area) = ⊤
  · exact htop.symm ▸ le_top
  have ht := sub_pos.mpr hs
  have hz : Continuous z := S.proper.continuous.sub continuous_const
  have hv : Continuous v := S.continuous_meanCurvature
  have hw : Continuous w := by unfold w backwardGaussian; fun_prop
  have hG : Continuous G := by
    have hD := h.1.continuous_fderiv one_ne_zero
    have hf := h.1.continuous
    unfold G perturbedLoss gaussianParticleLoss
    fun_prop
  have hL : Continuous L := by unfold L gaussianParticleLoss; fun_prop
  have hw₀ (x : M) : 0 ≤ w x := (backwardGaussian_pos 2 hs _).le
  have hB₀ (x : M) : 0 ≤ B x := div_nonneg (hw₀ x) ht.le
  have hL₀ (x : M) : 0 ≤ L x := mul_nonneg (hw₀ x) (gaussianParticleLoss_nonneg ht _ _)
  have hLG (x : M) : L x ≤ G x := mul_le_mul_of_nonneg_left (h.loss_le _ _ ht) (hw₀ x)
  have hG₀ : 0 ≤ᵐ[S.area] G := Eventually.of_forall fun x ↦ (hL₀ x).trans (hLG x)
  have hiG : Integrable G S.area := ⟨hG.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hG₀).mpr (lt_top_iff_ne_top.mpr htop)⟩
  have hiL : Integrable L S.area :=
    hiG.mono' hL.aestronglyMeasurable (Eventually.of_forall fun x ↦
      (Real.norm_of_nonneg (hL₀ x)).trans_le (hLG x))
  have hiB : Integrable B S.area := ⟨(hw.div_const _).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hB₀)).mpr hfinite⟩
  obtain ⟨hi₁,he₁⟩ := integrable_gaussian_flux_zero S y hs hiB hiL
  let Y (x : E) := gaussianSpatialTest f T s y x • (x-y)
  obtain ⟨hi₂,he₂⟩ := material_integral_flux_zero S Y
    ((gaussianSpatialTest_contDiff h.1 T s y).smul (contDiff_id.sub contDiff_const))
    (gaussianSpatialField_compact h.2.1 hs y)
  have hi := (hiG.add (hi₁.const_mul c)).add hi₂
  have hpt (x : M) := h.pointwise (S.position x,S.tangentPlane x) (S.meanCurvature x) y hs
    (S.inner_meanCurvature_tangentProjection_eq_zero _ _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (le_lintegral_add _ _).trans ?_
  have hnn := h.constants.1
  have hpos (x : M) := add_nonneg (mul_nonneg hnn (hB₀ x))
    (mul_nonneg (hw₀ x) (sq_nonneg ‖r x‖))
  refine (lintegral_mono (μ := S.area) (g := fun x ↦ ENNReal.ofReal
    (G x + c * (w x * gaussianFlux (T-s) (z x) (v x) ((S.tangentPlane x).val (z x))) +
      (surfaceVarifoldDivergence Y (S.position x,S.tangentPlane x) + ⟪v x,Y (S.position x)⟫_ℝ)))
    (fun x ↦ ?_)).trans ?_
  · rw [← ENNReal.ofReal_mul hnn,← ENNReal.ofReal_add
      (mul_nonneg hnn (hB₀ x)) (mul_nonneg (hw₀ x) (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (hpt x)
  erw [← ofReal_integral_eq_lintegral_ofReal hi
    (.of_forall fun x ↦ (hpos x).trans (hpt x)),← ofReal_integral_eq_lintegral_ofReal hiG hG₀]
  erw [integral_add (hiG.add (hi₁.const_mul c)) hi₂,integral_add hiG (hi₁.const_mul c),
    integral_const_mul,he₁,he₂,mul_zero,add_zero,add_zero]

end LeanGeometry.Ilmanen1995
