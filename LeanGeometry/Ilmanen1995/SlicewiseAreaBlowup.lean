module

public import LeanGeometry.Ilmanen1995.SlicewiseMovingArea
import LeanGeometry.Ilmanen1995.VagueCompactness
import Mathlib.Tactic.Positivity

/-! # All negative times from a single area limit in a slicewise proper flow -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Huisken1990
open scoped ContDiff ENNReal NNReal InnerProductSpace Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A limit at the reference time suffices. The same indices work at
every negative time, and the other slices are determined by that limit. -/
public theorem weak_area_blowup_of_reference_limit_of_slicewise_proper_flow [Nonempty M]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (hT : 0 < T) (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0))
    {ν : Measure E} [ν.Regular]
    (hν : VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (k j)
      (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x))) (-1)) atTop ν) :
    let m := (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x)))
    let V (t : ℝ) := dilateAreaMeasure (Real.sqrt (-t)) ν
    IsWeakAreaBlowupAt (Ico 0 T) m y T V ∧
      ∀ t < 0, VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (k j) m t)
        atTop (V t) := by
  intro m V
  have hreg (t : ℝ) (ht : t < 0) : (V t).Regular := by
    have hr := regular_parabolicAreaRescale (0:E)
      (inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr ht))) ν
    rwa [parabolicAreaRescale_zero,inv_inv] at hr
  have hl (t : ℝ) (ht : t < 0) := normalized_area_moving_of_slicewise_proper_flow
    F hF hImm hProper hFlow y hD hInitial hT k hp hz hν ht
    (u := t) (t := fun _ ↦ t) (.of_forall fun _ ↦ ⟨le_rfl,le_rfl⟩)
  have hv (t : ℝ) (ht : t < 0) : VagueMeasureTendsto
      (fun j ↦ parabolicAreaFlowRescale y T (k j) m t) atTop (V t) := by
    have ha := Real.sqrt_pos.mpr (neg_pos.mpr ht)
    have h := (hl t ht).parabolicAreaRescale 0 (inv_pos.mpr ha)
    simp only [normalizedNegativeArea,parabolicAreaRescale_zero_comp,mul_inv_cancel₀ ha.ne'] at h
    simp only [parabolicAreaRescale_zero,inv_inv] at h
    simpa [V,m,dilateAreaMeasure] using h
  refine ⟨⟨k,hp,hz,fun t ht ↦ ?_⟩,hv⟩
  let := hreg t ht
  refine ⟨this,inferInstance,?_,hv _ ht⟩
  simpa only [sub_self] using
    (eventually_parabolicTime_mem_Ioo hp hz ht hT (s := T)).mono
      (fun _ h ↦ Ioo_subset_Ico_self h)

/-- Along any prescribed sequence of positive scales, a single
subsequence converges at all negative times to the dilations of a
Radon measure. No prior area blowup, time-slope bound or genus bound is
an input. A centered initial area bound is sufficient. -/
public theorem exists_weak_area_blowup_of_slicewise_proper_flow [Nonempty M]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (hT : 0 < T) (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0)) :
    let m := (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s,x)))
    ∃ (σ : ℕ → ℕ) (ν : Measure E), StrictMono σ ∧ ν.Regular ∧
      IsWeakAreaBlowupAt (Ico 0 T) m y T (fun t ↦ dilateAreaMeasure (Real.sqrt (-t)) ν) ∧
      ∀ t < 0, VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (k (σ j)) m t)
        atTop (dilateAreaMeasure (Real.sqrt (-t)) ν) := by
  intro m
  have ht : ∀ᶠ j in atTop, T + k j^2 * (-1) ∈ Ico 0 T := by
    simpa using ((eventually_parabolicTime_mem_Ioo hp hz (by norm_num : (-1:ℝ) < 0)
      hT (s := T)).mono fun _ h ↦ Ioo_subset_Ico_self h)
  obtain ⟨n,hn⟩ := eventually_atTop.mp ht
  let ψ (j : ℕ) := j+n
  have hψ : StrictMono ψ := fun _ _ h ↦ Nat.add_lt_add_right h n
  let P (j : ℕ) := parabolicAreaFlowRescale y T (k (ψ j)) m (-1)
  have hb (K : Set E) (hK : IsCompact K) : ∃ C : ℝ≥0, ∀ j, P j K ≤ C := by
    obtain ⟨R,hR,hK'⟩ := hK.isBounded.subset_ball_lt 0 (0:E)
    refine ⟨(gaussianBallGrowthConstant*D*R^2).toNNReal,fun j ↦ ?_⟩
    exact (measure_mono hK').trans (centered_area_rescale_of_slicewise_proper_flow
      F hF hImm hProper hFlow y hD hInitial hT (hn (ψ j) (Nat.le_add_left _ _)) (hp _) hR)
  obtain ⟨ν,φ,hφ,hreg,hv⟩ := exists_vague_subseq_of_uniform_compact_mass P hb
  have hs := hψ.comp hφ
  exact ⟨ψ ∘ φ,ν,hs,hreg,weak_area_blowup_of_reference_limit_of_slicewise_proper_flow
    F hF hImm hProper hFlow y hD hInitial hT (k ∘ (ψ ∘ φ)) (fun j ↦ hp _)
    (hz.comp hs.tendsto_atTop) hv⟩

end LeanGeometry.Ilmanen1995
