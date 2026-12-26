module

public import LeanGeometry.Ilmanen1995.PointwiseShrinkerEquation
import Mathlib.Geometry.Manifold.PartitionOfUnity
import all LeanGeometry.Ilmanen1995.FrozenChartVariation
import all LeanGeometry.Ilmanen1995.DifferentiatedChartHolder
import all LeanGeometry.Geometry.Submanifold.Variation.Chart
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Commuting the weak partial derivatives using translations of two C¹ functions -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff NNReal Topology

namespace SurfaceSchauder

open MeasureTheory

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)
variable {V : Set Plane} {f g φ : Plane → ℝ}

private theorem shift_diff (hg : ContDiff ℝ 1 g) (w y : Plane) :
    fderiv ℝ (fun z ↦ g (w+z)) y = fderiv ℝ g (w+y) := by
  have hh := (hg.differentiable_one (w+y)).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_add w)
  exact hh.fderiv

private theorem shift_integral_diff (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) :
    HasFDerivAt (fun z ↦ ∫ y, f y * g (y+z))
      (∫ y, f y • fderiv ℝ g y) (0 : Plane) := by
  have hd (y : Plane) : Differentiable ℝ (fun z ↦ g (y+z)) :=
    hg.differentiable_one.comp (differentiable_const y |>.add differentiable_id)
  let T (z y : Plane) := f y * g (y+z)
  have ht (z y : Plane) : fderiv ℝ (fun u ↦ T u y) z = f y • fderiv ℝ g (y+z) := by
    unfold T
    rw [fderiv_const_mul (a := fun u ↦ g (y+u)) (hd y z),shift_diff hg]
  have h := hasFDerivAt_integral_of_continuousOn_fderiv (F := T) (𝕜 := ℝ)
    (μ := volume) (x₀ := (0 : Plane)) univ_mem hc hc.measurableSet
    hc.measure_lt_top.ne (Subset.refl _)
    ((hf.comp continuous_snd).mul (hg.continuous.comp
      (continuous_snd.add continuous_fst))).continuousOn
    (fun y _ ↦ ((hd y).const_mul (f y)).differentiableOn)
    (by
      simp_rw [ht]
      exact ((hf.comp continuous_snd).smul ((hg.continuous_fderiv one_ne_zero).comp
        (continuous_snd.add continuous_fst))).continuousOn)
  have hz (y : Plane) (hy : y ∉ tsupport f) : f y = 0 :=
    notMem_support.mp fun h' ↦ hy (subset_tsupport f h')
  simp only [ht,add_zero] at h
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy ↦ by rw [hz y hy,zero_smul])] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall (fun z ↦ ?_))
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy ↦ by simp only [hz y hy,zero_mul])).symm

private theorem shift_partial_apply (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (w : Plane) :
    (∫ y, f y • fderiv ℝ g y) w = ∫ y, f y * partialAlong w g y := by
  have hi : Integrable (fun y ↦ f y • fderiv ℝ g y) :=
    (hf.smul (hg.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport
      (hc.smul_right)
  rw [ContinuousLinearMap.integral_apply hi]
  simp only [partialAlong,smul_apply,smul_eq_mul]

private theorem shift_ibp (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (v z : Plane) :
    (∫ y, partialAlong v f y * g (y+z)) = -(∫ y, partialAlong v g y * f (y + -z)) := by
  let := planeHaar
  have he := integral_cutoff_divergence_on_open volume (fun _ : Unit ↦ v)
    isOpen_univ hf hc (subset_univ _) (B := fun _ y ↦ g (y+z))
    (fun _ ↦ (hg.comp (contDiff_id.add contDiff_const)).contDiffOn)
  have ht (y : Plane) : fderiv ℝ (fun y ↦ g (y+z)) y = fderiv ℝ g (y+z) := by
    exact ((hg.differentiable_one (y+z)).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).add_const z)).fderiv
  simp only [ht,Fintype.sum_unique] at he
  rw [← integral_add_right_eq_self (fun y ↦ partialAlong v g y * f (y + -z)) z]
  simpa only [partialAlong,mul_comm,add_neg_cancel_right,neg_neg] using congrArg Neg.neg he.symm

private theorem skew_compact (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ 1 g) (hk : HasCompactSupport g) (v w : Plane) :
    (∫ y, partialAlong v f y * partialAlong w g y) =
    ∫ y, partialAlong w f y * partialAlong v g y := by
  have h1 : Continuous (partialAlong v f) := (hf.continuous_fderiv one_ne_zero).clm_apply
    continuous_const
  have h2 : Continuous (partialAlong v g) := (hg.continuous_fderiv one_ne_zero).clm_apply
    continuous_const
  have hs : HasCompactSupport (partialAlong v f) := hc.fderiv_apply ℝ v
  have ht : HasCompactSupport (partialAlong v g) := hk.fderiv_apply ℝ v
  have hl := shift_integral_diff h1 hs hg
  have hr := shift_integral_diff h2 ht hf
  have hy := hr
  rw [← neg_zero (G := Plane)] at hy
  have hz := (hy.comp (0 : Plane) (hasFDerivAt_id (𝕜 := ℝ) (0 : Plane)).neg).neg
  have he := hl.unique (hz.congr_of_eventuallyEq
    (Eventually.of_forall (shift_ibp hf hc hg v)))
  have hh := DFunLike.congr_fun he w
  rw [shift_partial_apply h1 hs hg] at hh
  simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    map_neg,neg_neg] at hh
  simpa only [shift_partial_apply h2 ht hf,mul_comm] using hh

private theorem test_smooth (ho : IsOpen V) (hf : ContDiff ℝ 1 f)
    (hs : tsupport f ⊆ V) (hg : ContDiffOn ℝ 1 g V) :
    ContDiff ℝ 1 (fun y ↦ f y * g y) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ V
  · exact hf.contDiffAt.mul (hg.contDiffAt (ho.mem_nhds hy))
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport f).isOpen_compl.eventually_mem
      (show y ∈ (tsupport f)ᶜ from fun h ↦ hy (hs h))] with z hz
    rw [notMem_support.mp (fun h ↦ hz (subset_tsupport f h)),zero_mul]

private theorem skew_test (ho : IsOpen V) (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ V) (hg : ContDiffOn ℝ 1 g V)
    (v w : Plane) :
    (∫ y, partialAlong v f y * partialAlong w g y) =
    ∫ y, partialAlong w f y * partialAlong v g y := by
  obtain ⟨B,hB,hKB,hBV,hcB⟩ := exists_open_between_and_isCompact_closure hc ho hs
  obtain ⟨D,hD,hKD,hDB,_⟩ := exists_open_between_and_isCompact_closure hc hB hKB
  obtain ⟨χ,hχ,_,hχs,hχ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 1) hB isClosed_closure hDB
  let Z (y : Plane) := χ y * g y
  have hχ' : tsupport χ = closure B := by rw [tsupport,hχs]
  have hd : ContDiff ℝ 1 Z := test_smooth ho hχ (hχ'.subset.trans hBV) hg
  have hk : HasCompactSupport Z :=
    (show HasCompactSupport χ from (show IsCompact (tsupport χ) by rwa [hχ'])).mul_right
  have he (v w : Plane) : (fun y ↦ partialAlong v f y * partialAlong w Z y) =
      fun y ↦ partialAlong v f y * partialAlong w g y := by
    funext y
    by_cases hy : y ∈ tsupport f
    · have hh : Z =ᶠ[𝓝 y] g := by
        filter_upwards [hD.mem_nhds (hKD hy)] with z hz
        dsimp only [Z]
        rw [(hχ1 z).mp (subset_closure hz),one_mul]
      simp only [partialAlong,hh.fderiv_eq]
    · have hh : partialAlong v f y = 0 := notMem_support.mp fun hm ↦
        hy (tsupport_fderiv_apply_subset ℝ v (subset_tsupport _ hm))
      rw [hh,zero_mul,zero_mul]
  simpa only [he] using skew_compact hf hc hd hk v w

end SurfaceSchauder

end LeanGeometry.Ilmanen1995
