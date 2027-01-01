module

public import LeanGeometry.Ilmanen1995.CylinderKernel
public import LeanGeometry.Ilmanen1995.CylinderCounterexample
public import LeanGeometry.Ilmanen1995.ShrinkerBrakkeContinuation
public import LeanGeometry.Ilmanen1995.SlicewiseIntegralBlowup
import Mathlib.Tactic.Positivity

/-! # A counterexample to the fixed kernel in Lemma 8(c), p. 15

Both Brakke families satisfy (16) through their extinction times. Every
positive sequence of scales approaching zero gives the same limit at every
real time, so a further subsequence cannot repair the fixed-time kernel.
-/

noncomputable section
namespace LeanGeometry.Ilmanen1995.ShrinkingCylinder

open MeasureTheory Set Function Filter Metric Topology
open scoped Manifold ContDiff ENNReal Topology
local notation "E" => EuclideanSpace ℝ (Fin 3)


/-- Original and limiting measures, with zero mass from extinction onward. -/
@[expose] public def original := extinguished limitMass 1
@[expose] public def tangent := extinguished limitMass 0

public theorem original_eq {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    original t = slices t := by
  rw [original,extinguished,ite_eq_left ht.2,slices_eq ht,limitMass,radius,
    show -2 * (t - 1) = 2 * (1 - t) by ring]

public theorem tangent_eq {t : ℝ} (ht : t < 0) : tangent t = limitMass t := by
  rw [tangent,extinguished,ite_eq_left ht,sub_zero]

private theorem limit_area {t : ℝ} (ht : t < 0) (z : E) {r : ℝ} (hr : 0 < r) :
    limitMass t (ball z r) ≤ ENNReal.ofReal (8 * Real.pi * r^2) := by
  rw [limitMass,Measure.restrict_apply measurableSet_ball,inter_comm]
  exact area_bound (Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg (by norm_num) ht)) z r hr

private theorem compact_bound (K : Set E) (hK : IsCompact K) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t < 0, limitMass t K ≤ C := by
  obtain ⟨R,hR,hsub⟩ := hK.isBounded.subset_ball_lt 0 (0:E)
  exact ⟨_,ENNReal.ofReal_lt_top,fun _ ht ↦ (measure_mono hsub).trans (limit_area ht 0 hR)⟩

private theorem shrinker_data :
    ∃ (W : Measure (SurfaceVarifoldPoint E)) (θ : E → ℝ) (P : ℝ → E → SurfacePlane E)
      (d : ℝ), W.Regular ∧ IsWeakStaticSurfaceShrinker W ∧
      HasRectifiableShrinkerEvolution W limitMass θ P ∧
      HasGaussianBlowupDensity slices 0 1 limitMass d := by
  obtain ⟨hF,hi,hp,he,h6,hg,_,_,_,_,k,hk,hz,hν,_⟩ := theorem1_printed_counterexample.{0}
  have hinit (z : E) (r : ℝ) (hr : 0 < r) :
      smoothFlowArea flow hF 0 ((fun x ↦ flow (0,x)) ⁻¹' ball z r) ≤
        ENNReal.ofReal (8 * Real.pi * r^2) := by
    have ht : (0:ℝ) ∈ Ico 0 1 := by norm_num
    exact ((smoothFlowArea_eq_lintegral_fiber_card flow hF ht (hi _ ht) (hp _ ht)).2.2 _
      measurableSet_ball).trans_le (h6 z r hr)
  obtain ⟨W,A,θ,τ,P,d,_,h,_⟩ := exists_integral_slices_of_slicewise_convergent_zoom
    flow hF hi hp (fun s hs ↦ he s (Ioo_subset_Ico_self hs)) 0 (D := 8) (by norm_num) hinit
    (G := 0) (by simp [hg]) zero_lt_one k hk hz (ν := limitMass) hν
  obtain ⟨_,hw,hs,_,_,_,_,hevol,_,hd,_⟩ := h
  exact ⟨W,θ,P,d,hw,hs,hevol,hd⟩

/-- The original time domain eventually covers every test time, and all
sufficiently small zooms already equal the eventual limit. -/
public theorem full_zoom {k : ℕ → ℝ} (hp : ∀ n, 0 < k n)
    (hz : Tendsto k atTop (𝓝 0)) (t : ℝ) :
    (tangent t).Regular ∧ (∀ᶠ n in atTop, 1 + k n^2 * t ∈ Ici (0:ℝ)) ∧
      VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale 0 1 (k n) original t)
        atTop (tangent t) := by
  by_cases ht : t < 0
  · rw [tangent_eq ht]
    obtain ⟨hr,htime,_⟩ := convergence hp hz ht
    refine ⟨hr,htime.mono (fun _ hn ↦ hn.1),fun f _ _ ↦ tendsto_const_nhds.congr' ?_⟩
    filter_upwards [htime] with n hn
    rw [parabolicAreaFlowRescale,original_eq hn]
    exact congrArg (fun μ ↦ ∫ x, f x ∂μ) (zoom (hp n) hn).symm
  have hs (n : ℕ) : 1 ≤ 1 + k n^2*t :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (le_of_not_gt ht))
  rw [tangent,extinguished,ite_eq_right ht]
  refine ⟨inferInstance,.of_forall (fun n ↦ zero_le_one.trans (hs n)),
    fun f _ _ ↦ tendsto_const_nhds.congr' (.of_forall fun n ↦ ?_)⟩
  simp [parabolicAreaFlowRescale,original,extinguished,not_lt.mpr (hs n),parabolicAreaRescale]

public theorem unique_tangent {ν : ℝ → Measure E}
    (h : IsWeakAreaBlowupOn (Ici 0) univ original 0 1 ν) : ν = tangent := by
  obtain ⟨k,hp,hz,hk⟩ := h
  funext t
  let _ := (hk t (mem_univ _)).1
  let _ := (full_zoom hp hz t).1
  exact (hk t (mem_univ _)).2.2.2.unique (full_zoom hp hz t).2.2

/-- Both families satisfy (16) for all real times. The source obeys (6),
every sequence converges, and (a), (b), and the moving-kernel version of
(c) hold with a common limit. The final two conclusions exclude (c) as
printed, including any attempt to pass to another limiting subsequence. -/
public theorem lemma8c_counterexample :
    (∃ P H, HasSpatialBrakkeEvolution original P H) ∧
    (∀ z : E, ∀ r > 0, original 0 (ball z r) ≤ ENNReal.ofReal (8 * Real.pi * r^2)) ∧
    (∀ k : ℕ → ℝ, (∀ n, 0 < k n) → Tendsto k atTop (𝓝 0) →
      ∀ t : ℝ, (tangent t).Regular ∧ (∀ᶠ n in atTop, 1 + k n^2*t ∈ Ici (0:ℝ)) ∧
        VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale 0 1 (k n) original t)
          atTop (tangent t)) ∧
    IsWeakAreaBlowupOn (Ici 0) univ original 0 1 tangent ∧
    ∃ P H d, HasSpatialBrakkeEvolution tangent P H ∧
      (∀ t < 0, ∀ k > 0, tangent t = parabolicAreaFlowRescale 0 0 k tangent t) ∧
      (∀ x : E, H (-1) x + (1/2 : ℝ) • (x - (P (-1) x).val x) = 0) ∧
      0 < d ∧ HasGaussianBlowupDensity original 0 1 tangent d ∧
      surfaceGaussianMass (tangent (-9)) 0 0 (-1) < d ∧
      ¬ ∃ ν : ℝ → Measure E, IsWeakAreaBlowupOn (Ici 0) univ original 0 1 ν ∧
        ∀ t < 0, Tendsto (fun u ↦ surfaceGaussianMass (original u) 0 1 u)
          (𝓝[<] 1) (𝓝 (surfaceGaussianMass (ν t) 0 0 (-1))) := by
  obtain ⟨W,θ,P,d,hw,hs,he,hd⟩ := shrinker_data
  let _ := hw
  have hgauss : HasGaussianBlowupDensity original 0 1 tangent d := by
    constructor
    · refine hd.1.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ) < 1)] with u hu
      rw [original_eq (Ioo_subset_Ico_self hu)]
    intro t ht
    rw [tangent_eq ht]
    exact hd.2 t ht
  obtain ⟨hpos,hbad⟩ := fixed_kernel_lt hd
  have hlt : surfaceGaussianMass (tangent (-9)) 0 0 (-1) < d := by
    rw [tangent_eq (by norm_num : (-9:ℝ) < 0)]
    exact hbad
  refine ⟨⟨_,_,he.spatialBrakke_extinguished hs compact_bound 1⟩,?_,fun _ hp hz ↦ full_zoom hp hz,
    ?_,_,_,d,he.spatialBrakke_extinguished hs compact_bound 0,?_,?_,hpos,hgauss,hlt,?_⟩
  · intro z r hr
    rw [original,extinguished,ite_eq_left zero_lt_one]
    exact limit_area (by norm_num) z hr
  · obtain ⟨k,hp,hz,_⟩ := blowup
    refine ⟨k,hp,hz,fun t _ ↦ ?_⟩
    obtain ⟨hr,h⟩ := full_zoom hp hz t
    let _ := hr
    exact ⟨hr,inferInstance,h⟩
  · intro t ht k hk
    rw [tangent_eq ht,parabolicAreaFlowRescale,zero_add,
      tangent_eq (mul_neg_of_pos_of_neg (pow_pos hk 2) ht)]
    simpa only [parabolicAreaFlowRescale,zero_add] using he.selfSimilar ht hk
  · intro x
    simp [weakShrinkerLiftedMeanCurvature,surfaceVarifoldNormalPosition]
  · rintro ⟨ν,hν,h⟩
    rw [unique_tangent hν] at h
    exact hlt.ne (tendsto_nhds_unique (h (-9) (by norm_num)) hgauss.1)

end LeanGeometry.Ilmanen1995.ShrinkingCylinder
