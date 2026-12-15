module

public import LeanGeometry.Ilmanen1995.RegularBallEulerFlux
import all LeanGeometry.Ilmanen1995.RegularBallEulerFlux
import all LeanGeometry.Ilmanen1995.RegularBallSignedCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Real-valued coarea integrals in the unit annulus -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace ENNReal Manifold unitInterval

local notation "Plane" => ℝ × ℝ
local notation "std" => Module.Basis.finTwoProd ℝ
local notation "J°" => Ioo (0 : ℝ) 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
namespace ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  {S : ProperImmersedSurfaceSlice M E} {y : E} (K : S.RadialCoareaKernel y 1)
  [BorelSpace M]

local notation "J" => Ioo (1 : ℝ) 2
local notation "rad" => fun x : M ↦ ‖S.position x-y‖
local notation "shell" => (rad) ⁻¹' J
local notation "outer" => S.position ⁻¹' Metric.closedBall y 2

omit [FiniteDimensional ℝ E] in
private theorem exterior_radial_ae (r : ℝ) :
    ∀ᵐ x ∂K.exteriorSlice r, ‖S.position x-y‖ = r := by
  rw [← K.exteriorSlice_support r]
  exact ae_restrict_mem ((S.proper.continuous.sub continuous_const).norm.measurable
    (measurableSet_singleton r))

omit [FiniteDimensional ℝ E] in
private theorem shell_lintegral (f : M → ℝ) (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) :
    Measurable (fun r ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂K.exteriorSlice r) ∧
    (∫⁻ r in J, ∫⁻ x, ENNReal.ofReal (f x) ∂K.exteriorSlice r) =
      ∫⁻ x in (shell), ENNReal.ofReal (f x * ‖K.gradient x‖) ∂S.area := by
  have hρ : Measurable (rad) := (S.proper.continuous.sub continuous_const).norm.measurable
  let W (x) := ENNReal.ofReal (f x)
  have hW : Measurable W := hf.ennreal_ofReal
  refine ⟨(K.exteriorSlice_coarea W hW).1,?_⟩
  have hcut := (K.exteriorSlice_coarea ((shell).indicator W) (hW.indicator (hρ measurableSet_Ioo))).2
  rw [← lintegral_indicator measurableSet_Ioo,← lintegral_indicator (hρ measurableSet_Ioo)]
  refine Eq.trans ?_ (hcut.symm.trans ?_)
  · apply lintegral_congr
    intro r
    by_cases hr : r ∈ J
    · rw [indicator_of_mem hr]
      apply lintegral_congr_ae
      filter_upwards [exterior_radial_ae K r] with x hx
      rw [indicator_of_mem (show x ∈ (shell) by simp only [mem_preimage,hx]; exact hr)]
    rw [indicator_of_notMem hr]
    symm
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [exterior_radial_ae K r] with x hx
    exact indicator_of_notMem (show x ∉ (shell) by simp only [mem_preimage,hx]; exact hr) _
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ (shell)
  · have hJ : K.exteriorJacobian x = ENNReal.ofReal ‖K.gradient x‖ :=
      indicator_of_mem (show x ∈ (rad) ⁻¹' Ioi 1 from hx.1) _
    rw [indicator_of_mem hx,indicator_of_mem hx,hJ,ENNReal.ofReal_mul (h0 _)]
  rw [indicator_of_notMem hx,indicator_of_notMem hx,zero_mul]

omit [FiniteDimensional ℝ E] in
private theorem shell_integral (f : M → ℝ) (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (hi : IntegrableOn (fun x ↦ f x * ‖K.gradient x‖) (shell) S.area) :
    (∀ᵐ r ∂volume.restrict J, Integrable f (K.exteriorSlice r)) ∧
    IntegrableOn (fun r ↦ ∫ x, f x ∂K.exteriorSlice r) J ∧
    (∫ r in J, ∫ x, f x ∂K.exteriorSlice r) = ∫ x in (shell), f x * ‖K.gradient x‖ ∂S.area := by
  let L (r : ℝ) := ∫⁻ x, ENNReal.ofReal (f x) ∂K.exteriorSlice r
  obtain ⟨hm,he⟩ := shell_lintegral K f hf h0
  have hpos : 0 ≤ᵐ[S.area.restrict (shell)] fun x ↦ f x * ‖K.gradient x‖ :=
    Eventually.of_forall fun x ↦ mul_nonneg (h0 x) (norm_nonneg _)
  have htop : (∫⁻ r in J, L r) ≠ ⊤ :=
    (he.trans_lt ((hasFiniteIntegral_iff_ofReal hpos).mp hi.hasFiniteIntegral)).ne
  have hL : ∀ᵐ r ∂volume.restrict J, L r < ⊤ := ae_lt_top hm htop
  have he' : (fun r ↦ ∫ x, f x ∂K.exteriorSlice r) = fun r ↦ (L r).toReal :=
    funext fun r ↦ integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hf.aestronglyMeasurable
  rw [he']
  refine ⟨hL.mono (fun r hr ↦ ⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)).mpr hr⟩),
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable htop,?_⟩
  rw [integral_toReal hm.aemeasurable hL,he,
    integral_eq_lintegral_of_nonneg_ae hpos hi.aestronglyMeasurable]

variable [T2Space M]

omit [FiniteDimensional ℝ E] [BorelSpace M] [T2Space M] in
private theorem shell_subset_outer :
    (shell) ⊆ (outer) := by
  intro x hx
  exact Metric.mem_closedBall.mpr ((dist_eq_norm _ _).trans_le hx.2.le)

private theorem shell_continuous_integrable {f : M → ℝ} (hf : Continuous f) :
    IntegrableOn f (shell) S.area := by
  let := S.area_compact_finite
  exact (hf.continuousOn.integrableOn_compact
    (S.proper.isCompact_preimage (isCompact_closedBall y 2))).mono_set (shell_subset_outer (S := S) (y := y))

omit [T2Space M] [FiniteDimensional ℝ E] in
private theorem shell_integral_radial_mul_ae (w : ℝ → ℝ) (f : M → ℝ) (r : ℝ) :
    (∫ x, w ‖S.position x-y‖ * f x ∂K.exteriorSlice r) =
      w r * ∫ x, f x ∂K.exteriorSlice r := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [exterior_radial_ae K r] with x hx
  rw [hx]

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
