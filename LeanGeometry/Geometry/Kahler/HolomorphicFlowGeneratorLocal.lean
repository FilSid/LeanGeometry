module

public import LeanGeometry.Geometry.Complex.HolomorphicLimit
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-! # Time differentiation of a local holomorphic flow

Average a continuous family of holomorphic maps on a short time interval.
The derivative of the average is close to the identity. In these coordinates
the flow law gives the orbit derivative by differentiating the endpoints
of an integral. Inverting the spatial differential gives holomorphic velocity.
-/

public section
namespace LeanGeometry.Kahler

open Set Filter MeasureTheory
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] {U : Set E} {A : Set ℝ} {F : ℝ → E → E}

private theorem joint_derivative_continuous (hA : IsOpen A) (hU : IsOpen U)
    (hc : ∀ t ∈ A, ∀ y ∈ U, ContinuousAt (Function.uncurry F) (t,y))
    (hd : ∀ t ∈ A, DifferentiableOn ℂ (F t) U)
    {t : ℝ} (ht : t ∈ A) {z : E} (hz : z ∈ U) :
    ContinuousAt (fun p : ℝ × E ↦ fderiv ℂ (F p.1) p.2) (t,z) := by
  have hl : TendstoLocallyUniformlyOn F (F t) (𝓝 t) U := by
    refine hU.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun y hy ↦ ?_
    rw [← nhds_prod_eq]
    exact (((hd t ht).differentiableAt (hU.mem_nhds hy)).continuousAt.comp
      continuousAt_snd).tendsto.prodMk_nhds (hc t ht y hy) |>.mono_right (nhds_le_uniformity _)
  obtain ⟨ha,hlim⟩ := analyticOnNhd_and_tendstoLocallyUniformlyOn_fderiv hU hl
    ((hA.eventually_mem ht).mono hd)
  have hD : ContinuousAt (fderiv ℂ (F t)) z :=
    (((ha z hz).contDiffAt : ContDiffAt ℂ ω (F t) z).fderiv_right (m := ω) (by simp)).continuousAt
  apply (hD.comp continuousAt_snd).tendsto.congr_uniformity
  rw [nhds_prod_eq]
  exact hU.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp hlim z hz

private theorem shifted_integral_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hA : IsOpen A) (hf : ∀ t ∈ A, ContinuousAt f t)
    {d : ℝ} (hi : uIcc 0 d ⊆ A) :
    HasDerivAt (fun s ↦ ∫ t in (0 : ℝ)..d, f (t + s)) (f d - f 0) 0 := by
  have h0 := hi left_mem_uIcc
  have hd := hi right_mem_uIcc
  have hint : IntervalIntegrable f volume 0 d :=
    ContinuousOn.intervalIntegrable fun t ht ↦ (hf t (hi ht)).continuousWithinAt
  have h := intervalIntegral.integral_hasFDerivAt hint
    (ContinuousAt.stronglyMeasurableAtFilter hA hf _ h0)
    (ContinuousAt.stronglyMeasurableAtFilter hA hf _ hd) (hf _ h0) (hf _ hd)
  have hp : HasDerivAt (fun s : ℝ ↦ (s,d+s)) (1,1) 0 :=
    (hasDerivAt_id' 0).prodMk ((hasDerivAt_id' 0).const_add d)
  rw [show ((0 : ℝ),d) = (0,d+(0 : ℝ)) by rw [add_zero]] at h
  have h' := h.comp_hasDerivAt 0 hp
  change HasDerivAt (fun s ↦ ∫ t in s..d+s, f t) ((1 : ℝ) • f d - (1 : ℝ) • f 0) 0 at h'
  simpa only [intervalIntegral.integral_comp_add_right, zero_add, one_smul] using h'

omit [FiniteDimensional ℂ E] in
private theorem small_time_invertible {G : ℝ → E →L[ℂ] E} (hA : IsOpen A)
    (h0 : (0 : ℝ) ∈ A) (hc : ∀ t ∈ A, ContinuousAt G t)
    (hG : G 0 = ContinuousLinearMap.id ℂ E) :
    ∃ d ∈ A, (d⁻¹ • ∫ t in (0 : ℝ)..d, G t).IsInvertible := by
  have hd := intervalIntegral.integral_hasDerivAt_right
    (show IntervalIntegrable G volume 0 0 from IntervalIntegrable.refl)
    (ContinuousAt.stronglyMeasurableAtFilter hA hc _ h0) (hc _ h0)
  have hi : (G 0).IsInvertible := ⟨ContinuousLinearEquiv.refl ℂ E, hG.symm⟩
  have ht := hd.tendsto_slope_zero
  simp only [zero_add, intervalIntegral.integral_same, sub_zero] at ht
  have ha : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ∈ A := mem_nhdsWithin_of_mem_nhds (hA.mem_nhds h0)
  exact (ha.and (ht.eventually hi.eventually_nhds)).exists

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
private theorem recover_velocity {H : E → E} {γ : ℝ → E} {v : E}
    (hc : ContinuousAt γ 0) (hh : DifferentiableAt ℂ H (γ 0))
    (hi : (fderiv ℂ H (γ 0)).IsInvertible) (hd : HasDerivAt (H ∘ γ) v 0) :
    HasDerivAt γ ((fderiv ℂ H (γ 0)).inverse v) 0 := by
  have h := HasFDerivAt.of_comp_of_leftInverse
    (f'symm := (fderiv ℂ H (γ 0)).inverse.restrictScalars ℝ)
    hc (hh.hasFDerivAt.restrictScalars ℝ) hd.hasFDerivAt EventuallyEq.rfl hi.inverse_apply_self
  have he := h.hasDerivAt
  change HasDerivAt γ ((fderiv ℂ H (γ 0)).inverse ((1 : ℝ) • v)) 0 at he
  rwa [one_smul] at he

/-- A local one-parameter family of holomorphic maps has holomorphic
velocity. The flow law is only needed for short shifts, before the orbit
has left the coordinate neighborhood. -/
theorem holomorphic_generator_of_local_flow (hA : IsOpen A) (ha : OrdConnected A)
    (h0 : (0 : ℝ) ∈ A) (hU : IsOpen U)
    (hc : ∀ t ∈ A, ∀ y ∈ U, ContinuousAt (Function.uncurry F) (t,y))
    (hd : ∀ t ∈ A, DifferentiableOn ℂ (F t) U)
    (hz : ∀ y ∈ U, F 0 y = y)
    (hadd : ∀ y ∈ U, ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ A, F t (F s y) = F (t + s) y)
    {z : E} (hzu : z ∈ U) :
    ContDiffAt ℂ ω (fun y ↦ deriv (fun s ↦ F s y) 0) z ∧
      HasDerivAt (fun s ↦ F s z) (deriv (fun s ↦ F s z) 0) 0 := by
  have hD := fun t ht y hy ↦ joint_derivative_continuous hA hU hc hd (t := t) ht (z := y) hy
  have he : F 0 =ᶠ[𝓝 z] id := (hU.eventually_mem hzu).mono hz
  have hid : fderiv ℂ (F 0) z = ContinuousLinearMap.id ℂ E := by
    rw [he.fderiv_eq, fderiv_id]
  obtain ⟨d,hdA,hi⟩ := small_time_invertible (G := fun t ↦ fderiv ℂ (F t) z) hA h0
    (fun t ht ↦ (hD t ht z hzu).comp (f := fun s ↦ (s,z))
      (continuousAt_id.prodMk continuousAt_const)) hid
  have hsub := ha.uIcc_subset h0 hdA
  let H := fun y ↦ d⁻¹ • ∫ t in (0 : ℝ)..d, F t y
  have hH (y : E) (hy : y ∈ U) : HasFDerivAt H
      (d⁻¹ • ∫ t in (0 : ℝ)..d, fderiv ℂ (F t) y) y := by
    refine (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      (𝕜 := ℂ) (μ := volume) (f := fun y t ↦ F t y) (hU.mem_nhds hy) ?_
      (fun t ht ↦ hd t (hsub ht)) ?_).const_smul d⁻¹
    · rintro ⟨v,t⟩ ⟨hv,ht⟩
      exact ((hc t (hsub ht) v hv).comp (x := (v,t)) (f := Prod.swap)
        continuous_swap.continuousAt).continuousWithinAt
    · rintro ⟨v,t⟩ ⟨hv,ht⟩
      exact ((hD t (hsub ht) v hv).comp (x := (v,t)) (f := Prod.swap)
        continuous_swap.continuousAt).continuousWithinAt
  have hH' : DifferentiableOn ℂ H U := fun y hy ↦ (hH y hy).differentiableAt.differentiableWithinAt
  have hD' : ContDiffAt ℂ ω (fderiv ℂ H) z :=
    ((hH'.analyticAt_of_finiteDimensional (hU.mem_nhds hzu)).contDiffAt :
      ContDiffAt ℂ ω H z).fderiv_right (by simp)
  have hinv : (fderiv ℂ H z).IsInvertible := (hH z hzu).fderiv.symm ▸ hi
  let V := fun y ↦ (fderiv ℂ H y).inverse (d⁻¹ • (F d y - y))
  have hv (y) (hy : y ∈ U) (hi' : (fderiv ℂ H y).IsInvertible) :
      HasDerivAt (fun s ↦ F s y) (V y) 0 := by
    have hc' (t) (ht : t ∈ A) : ContinuousAt (fun s ↦ F s y) t :=
      (hc t ht y hy).comp (f := fun s ↦ (s,y)) (continuousAt_id.prodMk continuousAt_const)
    have hshift := (shifted_integral_deriv hA hc' hsub).const_smul d⁻¹
    rw [hz y hy] at hshift
    have hcomp : HasDerivAt (H ∘ fun s ↦ F s y) (d⁻¹ • (F d y - y)) 0 := by
      apply hshift.congr_of_eventuallyEq
      filter_upwards [hadd y hy] with s hs
      exact congrArg (d⁻¹ • ·) (intervalIntegral.integral_congr fun t ht ↦ hs t (hsub ht))
    have hh : DifferentiableAt ℂ H (F 0 y) := by
      rw [hz y hy]
      exact (hH y hy).differentiableAt
    have hii : (fderiv ℂ H (F 0 y)).IsInvertible := by rwa [hz y hy]
    have h := recover_velocity (hc' 0 h0) hh hii hcomp
    rw [hz y hy] at h
    exact h
  have hm : ContDiffAt ℂ ω (F d) z :=
    ((hd d hdA).analyticAt_of_finiteDimensional (hU.mem_nhds hzu)).contDiffAt
  have hV : ContDiffAt ℂ ω V z :=
    (hinv.contDiffAt_map_inverse.comp z hD').clm_apply
      ((hm.sub contDiffAt_id).const_smul d⁻¹)
  refine ⟨hV.congr_of_eventuallyEq ?_, (hv z hzu hinv).differentiableAt.hasDerivAt⟩
  filter_upwards [hU.eventually_mem hzu, hD'.continuousAt.eventually hinv.eventually_nhds]
    with y hy hi'
  exact (hv y hy hi').deriv

end LeanGeometry.Kahler
