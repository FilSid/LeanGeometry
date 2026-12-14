module

public import LeanGeometry.Ilmanen1995.SlicewiseFlowDissipation
public import LeanGeometry.Ilmanen1995.UniformCurvature
import all LeanGeometry.Ilmanen1995.ParticleGaussianBounds
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Surface area growth and unweighted mean curvature dissipation

In the proof of (11) the spatial annulus requires a ball of radius
`2*r`, while the time interval still has length `r^2`. Fix the pole
`t+r^2` during exhaustion so the particle weight stays above `exp (-1)`
on the whole doubled cylinder.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Huisken1990
open scoped ContDiff ENNReal Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

private theorem setLIntegral_Ico_le_of_prefixes {a t : ℝ} (hat : a < t)
    (P : ℝ → ℝ≥0∞) {K : ℝ≥0∞} (h : ∀ b ∈ Ioo a t, (∫⁻ s in Ioc a b, P s) ≤ K) :
    (∫⁻ s in Ico a t, P s) ≤ K := by
  obtain ⟨u,hu,hwin,ht⟩ := exists_seq_strictMono_tendsto' hat
  have hUnion : Ioo a t = ⋃ n, Ioc a (u n) := by
    ext s
    constructor
    · intro hs
      obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds hs.2)).exists
      exact mem_iUnion.mpr ⟨n,hs.1,le_of_lt hn⟩
    · intro hs
      obtain ⟨n,hn⟩ := mem_iUnion.mp hs
      exact ⟨hn.1, hn.2.trans_lt (hwin n).2⟩
  have hmono : Monotone (fun n ↦ Ioc a (u n)) :=
    fun _ _ h ↦ Ioc_subset_Ioc_right (hu.monotone h)
  rw [← restrict_Ioo_eq_restrict_Ico,hUnion,setLIntegral_iUnion_of_directed _ hmono.directed_le]
  exact iSup_le fun n ↦ h _ (hwin n)

variable {M E : Type*} [MeasurableSpace M] [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E]

private theorem meanCurvature_cost_le_weighted
    (μ : Measure M) (X V : M → E) (hX : Measurable X) (y : E)
    {r R t s : ℝ} (hr : 0 < r) (hR : R ≤ 2*r) (hs : s ≤ t) :
    (∫⁻ x in X ⁻¹' Metric.ball y R, ENNReal.ofReal (‖V x‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal (2 * Real.exp 1) * ∫⁻ x, ENNReal.ofReal
        (backwardGaussian 0 (t+r^2) (X x-y) s * ‖V x‖ ^ 2 / 2) ∂μ := by
  have hB := hX (Metric.isOpen_ball (x := y) (ε := R)).measurableSet
  have ht := lt_add_of_pos_right t (sq_pos_of_pos hr)
  have e : (2*r)^2 / (4 * (t+r^2-t)) = 1 := by
    rw [add_sub_cancel_left]
    field_simp
    ring
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (setLIntegral_le_lintegral (X ⁻¹' Metric.ball y R) _)
  refine setLIntegral_mono' hB fun x hx ↦ ?_
  have hz : ‖X x-y‖ < R := by
    simpa only [mem_preimage,Metric.mem_ball,dist_eq_norm] using hx
  have h := particle_weight_ball_control _ (V x) hs ht (hz.trans_le hR)
  rw [e] at h
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.exp 1)]
  exact ENNReal.ofReal_le_ofReal h

variable [TopologicalSpace M] [ChartedSpace Plane M] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [BorelSpace M]

/-- Ilmanen (1995), (7) and (8) in dimension two at a fixed center.
The unweighted estimate covers every concentric ball up to twice the
radius of the time cylinder. No genus bound or terminal regularity
is required. Both integrals count material multiplicity. -/
public theorem area_and_meanCurvature_of_slicewise_proper_flow
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {t r : ℝ} (hr : 0 < r) (hTime : 0 ≤ t - r ^ 2) (ht : t ≤ T) :
    let H (s : ℝ) (x : M) := materialImmersionMeanCurvature (fun w ↦ F (s,w)) x
    let μ := smoothFlowArea F hF
    (∀ s ∈ Ico 0 T, ∀ R > 0, μ s ((fun x ↦ F (s,x)) ⁻¹' Metric.ball y R) ≤
      ENNReal.ofReal (gaussianBallGrowthConstant * D * R^2)) ∧
    ∀ R ∈ Ioc 0 (2*r), (∫⁻ s in Ico (t-r^2) t, ∫⁻ x in (fun z ↦ F (s,z)) ⁻¹' Metric.ball y R,
      ENNReal.ofReal (‖H s x‖ ^ 2) ∂μ s) ≤ ENNReal.ofReal (16 * Real.pi * Real.exp 1 * D * r^2) := by
  intro H μ
  have hMeas (s : ℝ) (hs : s ∈ Ico 0 T) : Measurable (fun x ↦ F (s,x)) :=
    (hProper s hs).continuous.measurable
  constructor
  · intro s hs R hR
    have hMass := (gaussian_mass_and_dissipation_of_slicewise_proper_flow F hF hImm
      hs.1 le_rfl (lt_add_of_pos_right s (sq_pos_of_pos hR)) hs.2 hProper hFlow y hD hInitial).1
    have hGrowth := measure_norm_lt_le_of_backwardGaussian_two (μ s) _
      ((hMeas s hs).sub_const y) hR hMass
    simpa only [Set.preimage,Metric.mem_ball,dist_eq_norm] using hGrowth
  intro R hR
  have hr₂ := sq_pos_of_pos hr
  apply setLIntegral_Ico_le_of_prefixes (sub_lt_self t hr₂)
  intro b hb
  have hT := hb.2.trans (lt_add_of_pos_right t hr₂)
  let P (s : ℝ) := ∫⁻ x, ENNReal.ofReal
    (backwardGaussian 0 (t+r^2) (F (s,x)-y) s * ‖H s x‖ ^ 2 / 2) ∂μ s
  have hCost := (gaussian_mass_and_dissipation_of_slicewise_proper_flow F hF hImm
    hTime hb.1.le hT (hb.2.trans_le ht) hProper hFlow y hD hInitial).2
  have hBudget : (∫⁻ s in Ioc (t-r^2) b, P s) ≤ ENNReal.ofReal (4 * Real.pi * (2*r^2) * D) := by
    rw [show t + r^2 - (t-r^2) = 2*r^2 by ring] at hCost
    exact le_trans (le_add_self (a := _) (b := _)) hCost
  refine (setLIntegral_mono' measurableSet_Ioc (g := fun s ↦ ENNReal.ofReal (2 * Real.exp 1) * P s)
    (fun s hs ↦ meanCurvature_cost_le_weighted (μ s) _ (H s)
      (hMeas s ⟨hTime.trans hs.1.le,(hs.2.trans_lt hb.2).trans_le ht⟩) y hr hR.2 (hs.2.trans hb.2.le))).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right hBudget _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.exp 1)]
  congr 1
  ring

end LeanGeometry.Ilmanen1995
