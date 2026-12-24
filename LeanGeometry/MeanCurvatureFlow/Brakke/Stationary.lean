module

public import LeanGeometry.MeanCurvatureFlow.Brakke.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Stationary integral varifolds give Brakke flows

A constant family of weights has zero curvature when its varifold is stationary.
For a time-dependent test, integrate its time derivative over the compact slab.
-/

namespace LeanGeometry.MeanCurvatureFlow.Brakke

open GMT.Varifold MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}
    {a b : ℝ} {φ : E × ℝ → ℝ}

private theorem stationary_test (ν : Measure E) [IsFiniteMeasureOnCompacts ν] (hab : a ≤ b)
    (hφ : IsTestOn univ a b φ) :
    SatisfiesInequality (fun _ ↦ ν) (fun _ ↦ 0) a b φ := by
  obtain ⟨hreg, K, hK, _, hs⟩ := hφ
  have hslice (t : ℝ) (ht : t ∈ Icc a b) : Integrable (fun x ↦ φ (x, t)) ν := by
    have hsup : Function.support (fun x ↦ φ (x, t)) ⊆ K := by
      intro x hx
      by_contra hn
      exact hx (hs t ht x (mem_univ _) hn)
    refine (integrableOn_iff_integrable_of_support_subset hsup).mp ?_
    apply ContinuousOn.integrableOn_compact hK
    intro x _
    exact ((hreg (x,t) ⟨mem_univ _, ht⟩).1.continuousAt.comp
      (f := fun z : E ↦ (z,t)) ((continuous_id.prodMk continuous_const).continuousAt)).continuousWithinAt
  let D := integrand (fun _ ↦ (0 : E → E)) φ
  have hder (x : E) (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun s ↦ φ (x, s)) (fderiv ℝ φ (x,t) (0,1)) t :=
    ((hreg (x,t) ⟨mem_univ _, ht⟩).1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      t ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
  have hEq (t : ℝ) (ht : t ∈ Icc a b) (x : E) :
      D t x = fderiv ℝ φ (x,t) (0,1) := by
    simp [D, integrand, (hder x t ht).deriv]
  have hD : ContinuousOn (Function.uncurry D) (Icc a b ×ˢ (univ : Set E)) := by
    have hc : ContinuousOn (fun q : ℝ × E ↦ fderiv ℝ φ (q.2,q.1) (0,1))
        (Icc a b ×ˢ (univ : Set E)) := by
      intro q hq
      have h := (hreg (q.2,q.1) ⟨mem_univ _, hq.1⟩).1.continuousAt_fderiv one_ne_zero
      exact ((h.comp (f := fun p : ℝ × E ↦ (p.2,p.1))
        (continuous_snd.prodMk continuous_fst).continuousAt).clm_apply continuousAt_const).continuousWithinAt
    exact hc.congr (fun q hq ↦ hEq q.1 hq.1 q.2)
  have hi : Integrable (Function.uncurry D)
      ((volume.restrict (Icc a b)).prod (ν.restrict K)) := by
    rw [Measure.prod_restrict]
    exact ContinuousOn.integrableOn_compact (isCompact_Icc.prod hK)
      (hD.mono (fun p hp ↦ ⟨hp.1, mem_univ _⟩))
  -- Off K the test vanishes throughout the slab. Its time derivative vanishes
  -- in the interior, which suffices inside the time integral.
  have hzero (t : ℝ) (ht : t ∈ Ioo a b) (x : E) (hx : x ∉ K) : D t x = 0 := by
    have hd : HasDerivAt (fun s ↦ φ (x,s)) 0 t := by
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs'
      exact hs s hs' x (mem_univ _) hx
    simp [D, integrand, hd.deriv]
  have ht : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo a b := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hinner : (fun t ↦ ∫ x in K, D t x ∂ν) =ᵐ[volume.restrict (Icc a b)]
      (fun t ↦ ∫ x, D t x ∂ν) := by
    filter_upwards [ht] with t h
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (hzero t h)
  have hFTC (x : E) : (∫ t in Icc a b, D t x) = φ (x, b) - φ (x, a) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ φ (x,s))
    · rw [uIcc_of_le hab]
      intro t ht'
      rw [hEq t ht' x]
      exact hder x t ht'
    · exact ContinuousOn.intervalIntegrable_of_Icc hab
        (hD.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun t h ↦ ⟨h, mem_univ x⟩))
  have ha := hslice a (left_mem_Icc.mpr hab)
  have hb := hslice b (right_mem_Icc.mpr hab)
  refine ⟨ha, hb, ?_, hi.integral_prod_left.congr hinner, ?_⟩
  · filter_upwards [ht, hi.prod_right_ae] with t h hr
    refine (integrableOn_iff_integrable_of_support_subset (s := K) ?_).mp hr
    intro x hx
    by_contra hn
    exact hx (hzero t h x hn)
  · change (∫ x, φ (x,b) ∂ν) - (∫ x, φ (x,a) ∂ν) ≤ ∫ t in Icc a b, ∫ x, D t x ∂ν
    rw [← integral_congr_ae hinner, integral_integral_swap hi]
    simp_rw [hFTC]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦
      sub_eq_zero.mpr ((hs b (right_mem_Icc.mpr hab) x (mem_univ _) hx).trans
        (hs a (left_mem_Icc.mpr hab) x (mem_univ _) hx).symm)), integral_sub hb ha]

/-- A stationary integral varifold in the whole ambient space gives a
time-independent integral Brakke flow on any interval. -/
public theorem stationary_flow {I : Set ℝ} {V : Measure (E × OpenGA.Grassmannian E m)}
    (hm : 0 < m) (hd : Module.finrank ℝ E = m + 1) (hI : OrdConnected I)
    (hV : IsIntegralOn univ V) (hs : IsStationaryOn univ V) :
    IsIntegralBrakkeFlowOn m univ I (fun _ ↦ weight V) := by
  have : IsFiniteMeasureOnCompacts (weight V) :=
    ⟨fun K hK ↦ hs.1.2.2 K hK (subset_univ _)⟩
  refine ⟨fun _ ↦ V, fun _ ↦ 0, hm, hd, isOpen_univ, hI,
    fun _ _ ↦ hs.1.2.1, fun _ _ ↦ aestronglyMeasurable_const,
    measurable_const, ae_of_all _ (fun _ ↦ ⟨hV, rfl, hasOrthogonalMeanCurvatureOn_zero_iff.mpr hs⟩),
    fun _ _ _ K hK hKU ↦ ⟨_, hs.1.2.2 K hK hKU, fun _ _ ↦ le_rfl⟩,
    ?_, fun _ _ hab _ _ hφ ↦ stationary_test (weight V) hab hφ⟩
  simp

end LeanGeometry.MeanCurvatureFlow.Brakke
