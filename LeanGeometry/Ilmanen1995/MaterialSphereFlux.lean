module

public import LeanGeometry.Ilmanen1995.RegularBallEulerFlux
public import LeanGeometry.Ilmanen1995.ExteriorShellCoarea
import all LeanGeometry.Ilmanen1995.RegularBallEulerFlux
import all LeanGeometry.Ilmanen1995.RegularBallSignedCurvature
import all LeanGeometry.Ilmanen1995.ExteriorShellCoarea
import Mathlib.Tactic.Linarith

/-! # Testing the exterior coarea formula with radial functions -/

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

variable [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] [BorelSpace M] in
private noncomputable def sphereFlux (K : S.RadialCoareaKernel y 1) (r : ℝ) :=
  r * ∫ x, ‖K.gradient x‖ ∂K.exteriorSlice r

omit [FiniteDimensional ℝ E] [T2Space M] [BorelSpace M] in
private noncomputable def sphereFluxOn (K : S.RadialCoareaKernel y 1) (U : Set M) (r : ℝ) :=
  r * ∫ x in U, ‖K.gradient x‖ ∂K.exteriorSlice r

private theorem shell_flux_nonnegative {U : Set M} (hU : MeasurableSet U)
    {w : ℝ → ℝ} (hw : Continuous w) (h0 : ∀ r, 0 ≤ w r) :
    IntegrableOn (fun r ↦ w r * sphereFluxOn K U r) J ∧
    IntegrableOn (fun x ↦ w ((rad) x) * ((rad) x * ‖K.gradient x‖^2)) (shell) (S.area.restrict U) ∧
    (∫ r in J, w r * sphereFluxOn K U r) =
      ∫ x in (shell), w ((rad) x) * ((rad) x * ‖K.gradient x‖^2) ∂S.area.restrict U := by
  let f := fun x ↦ (w ((rad) x) * (rad) x) * ‖K.gradient x‖
  have hr : Continuous (rad) := (S.proper.continuous.sub continuous_const).norm
  have hf : Continuous f := ((hw.comp hr).mul hr).mul K.continuous_gradient.norm
  have hi : IntegrableOn (fun x ↦ U.indicator f x * ‖K.gradient x‖) (shell) S.area := by
    rw [show (fun x ↦ U.indicator f x * ‖K.gradient x‖) =
        U.indicator (fun x ↦ f x * ‖K.gradient x‖) by
      funext x
      by_cases hx : x ∈ U <;> simp [hx]]
    exact (shell_continuous_integrable (hf.mul K.continuous_gradient.norm)).indicator hU
  have hnon (x) : 0 ≤ f x := mul_nonneg (mul_nonneg (h0 _) (norm_nonneg _)) (norm_nonneg _)
  obtain ⟨_,hJ,he⟩ := shell_integral K _ (hf.measurable.indicator hU) (indicator_nonneg
    (fun _ _ ↦ hnon _)) hi
  have hL : (fun r ↦ ∫ x, U.indicator f x ∂K.exteriorSlice r) = fun r ↦ w r * sphereFluxOn K U r := by
    funext r
    rw [show _ = (w r * r) * ∫ x, U.indicator (fun z ↦ ‖K.gradient z‖) x ∂K.exteriorSlice r from
      Eq.trans (integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp only [f,indicator_mul_right])) (shell_integral_radial_mul_ae K (fun r ↦ w r * r)
          (U.indicator fun x ↦ ‖K.gradient x‖) r)]
    rw [integral_indicator hU,sphereFluxOn,mul_assoc]
  have hR : (fun x ↦ U.indicator f x * ‖K.gradient x‖) =
      U.indicator (fun x ↦ w ((rad) x) * ((rad) x * ‖K.gradient x‖^2)) := by
    funext x
    by_cases hx : x ∈ U <;> simp [hx,f,mul_assoc,sq]
  rw [hL] at hJ
  rw [hR, IntegrableOn, integrable_indicator_iff hU,IntegrableOn,Measure.restrict_comm hU] at hi
  refine ⟨hJ,hi,?_⟩
  rw [← hL,he,hR,integral_indicator hU,Measure.restrict_comm hU]

private theorem shell_flux_on {U : Set M} (hU : MeasurableSet U)
    {w : ℝ → ℝ} (hw : Continuous w) :
    IntegrableOn (fun r ↦ w r * sphereFluxOn K U r) J ∧
    (∫ r in J, w r * sphereFluxOn K U r) =
      ∫ x in (shell), w ((rad) x) * ((rad) x * ‖K.gradient x‖^2) ∂S.area.restrict U := by
  let u := fun r ↦ max (w r) 0
  let v := fun r ↦ max (-w r) 0
  obtain ⟨hu,hu',heu⟩ := shell_flux_nonnegative K hU (w := u) (hw.max continuous_const) (fun _ ↦ le_max_right _ _)
  obtain ⟨hv,hv',hev⟩ := shell_flux_nonnegative K hU (w := v) (hw.neg.max continuous_const) (fun _ ↦ le_max_right _ _)
  have hs (x a : ℝ) : w x * a = u x * a - v x * a := by
    rw [← sub_mul]
    congr 1
    exact (max_zero_sub_max_neg_zero_eq_self (w x)).symm
  simp_rw [hs]
  exact ⟨hu.sub hv,by rw [integral_sub hu hv,integral_sub hu' hv',heu,hev]⟩

private theorem shell_flux {w : ℝ → ℝ} (hw : Continuous w) :
    IntegrableOn (fun r ↦ w r * sphereFlux K r) J ∧
    (∫ r in J, w r * sphereFlux K r) =
      ∫ x in (shell), w ((rad) x) * ((rad) x * ‖K.gradient x‖^2) ∂S.area := by
  simpa only [sphereFluxOn,Measure.restrict_univ,sphereFlux] using
    shell_flux_on K MeasurableSet.univ hw

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
