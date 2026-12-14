module

public import LeanGeometry.Ilmanen1995.GaussianAreaRatio
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Positivity

/-! # Removing the parabolic cutoff from a Gaussian energy inequality

Here the integrated cutoff estimate is an explicit input. Monotone
convergence applies to the mass and defect simultaneously, without any
hypothesis on the area ratio at positive time.
-/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

/-- The normalized cubic positive-part cutoff with radius `j + 1`. Its
argument is the squared spatial distance plus the parabolic time shift. -/
@[expose] public noncomputable def expandingParabolicCutoff (j : ℕ) (d : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (max (1 - d / ((j : ℝ) + 1) ^ 2) 0 ^ 3)

/-- The normalization is exactly the inverse sixth power of the radius. -/
public theorem expandingParabolicCutoff_eq_inv_sixth (j : ℕ) (d : ℝ) :
    expandingParabolicCutoff j d =
      ENNReal.ofReal (((j : ℝ) + 1)⁻¹ ^ 6 * max (((j : ℝ) + 1) ^ 2 - d) 0 ^ 3) := by
  let R := (j : ℝ) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  unfold expandingParabolicCutoff
  change ENNReal.ofReal (max (1 - d / R ^ 2) 0 ^ 3) =
    ENNReal.ofReal (R⁻¹ ^ 6 * max (R ^ 2 - d) 0 ^ 3)
  congr 1
  have he : 1 - d / R ^ 2 = (R ^ 2)⁻¹ * (R ^ 2 - d) := by
    field_simp [hR.ne']
  rw [he, ← mul_zero ((R ^ 2)⁻¹), ← mul_max_of_nonneg _ _ (by positivity),
    mul_pow, inv_pow, ← pow_mul]
  norm_num

/-- A fixed cutoff is a measurable function of its scalar argument. -/
public theorem measurable_expandingParabolicCutoff (j : ℕ) :
    Measurable (expandingParabolicCutoff j) := by
  unfold expandingParabolicCutoff
  fun_prop

/-- At a nonnegative parabolic distance, the exhausting cutoffs are bounded
above by one and increase with radius. -/
public theorem expandingParabolicCutoff_le_one {d : ℝ} (hd : 0 ≤ d) (j : ℕ) :
    expandingParabolicCutoff j d ≤ 1 := by
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have h := div_nonneg hd (sq_nonneg ((j : ℝ) + 1))
  exact pow_le_one₀ (le_max_right _ _) (max_le (by linarith) zero_le_one)

public theorem monotone_expandingParabolicCutoff {d : ℝ} (hd : 0 ≤ d) :
    Monotone fun j ↦ expandingParabolicCutoff j d := by
  intro i j hij
  apply ENNReal.ofReal_le_ofReal
  have hR : (i : ℝ) + 1 ≤ (j : ℝ) + 1 :=
    add_le_add_left (Nat.cast_le.mpr hij) _
  have hdiv : d / ((j : ℝ) + 1) ^ 2 ≤ d / ((i : ℝ) + 1) ^ 2 :=
    div_le_div_of_nonneg_left hd (by positivity) (pow_le_pow_left₀ (by positivity) hR 2)
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 (sub_le_sub_left hdiv 1)) 3

/-- The cutoff tends pointwise to one for every finite parabolic distance. -/
public theorem tendsto_expandingParabolicCutoff (d : ℝ) :
    Tendsto (fun j ↦ expandingParabolicCutoff j d) atTop (𝓝 1) := by
  have hR : Tendsto (fun j : ℕ ↦ (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have hR₂ : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (n := 2) (by decide)).comp hR
  have hd := hR₂.const_div_atTop d
  have harg : Tendsto (fun j : ℕ ↦ max (1 - d / ((j : ℝ) + 1) ^ 2) 0) atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero, max_eq_left zero_le_one] using (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hd).max
      (tendsto_const_nhds (x := (0 : ℝ)))
  simpa only [expandingParabolicCutoff, Function.comp_def, one_pow, ENNReal.ofReal_one] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (harg.pow 3)

/-- Monotone exhaustion commutes with the nonnegative weighted integral.
The underlying measure may have infinite total mass. -/
public theorem iSup_lintegral_mul_expandingParabolicCutoff
    {P : Type*} [MeasurableSpace P] (μ : Measure P) (w : P → ℝ≥0∞) (d : P → ℝ)
    (hw : Measurable w) (hd : Measurable d) (hd₀ : 0 ≤ᵐ[μ] d) :
    (⨆ j, ∫⁻ p, w p * expandingParabolicCutoff j (d p) ∂μ) = ∫⁻ p, w p ∂μ := by
  have hMeas (j : ℕ) : Measurable (fun p ↦ w p * expandingParabolicCutoff j (d p)) :=
    hw.mul ((measurable_expandingParabolicCutoff j).comp hd)
  have hMono (j : ℕ) : ∀ᵐ p ∂μ,
      w p * expandingParabolicCutoff j (d p) ≤ w p * expandingParabolicCutoff (j + 1) (d p) :=
    hd₀.mono fun p hp ↦ mul_le_mul_right (monotone_expandingParabolicCutoff hp (Nat.le_succ j)) _
  rw [← lintegral_iSup_ae hMeas hMono]
  apply lintegral_congr_ae
  filter_upwards [hd₀] with p hp
  have hSup : (⨆ j, expandingParabolicCutoff j (d p)) = 1 :=
    tendsto_nhds_unique (tendsto_atTop_iSup (monotone_expandingParabolicCutoff hp))
      (tendsto_expandingParabolicCutoff (d p))
  rw [← ENNReal.mul_iSup, hSup, mul_one]

/-- Remove the same cutoff from a slice mass and a spacetime defect bound.
A single combined estimate preserves the sum in the limit. -/
public theorem lintegral_add_le_of_expandingParabolicCutoff
    {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    (μ : Measure P) (ν : Measure Q) (w : P → ℝ≥0∞) (v : Q → ℝ≥0∞)
    (d : P → ℝ) (e : Q → ℝ) (hw : Measurable w) (hv : Measurable v)
    (hd : Measurable d) (he : Measurable e) (hd₀ : 0 ≤ᵐ[μ] d) (he₀ : 0 ≤ᵐ[ν] e)
    {B : ℝ≥0∞}
    (h : ∀ j, (∫⁻ p, w p * expandingParabolicCutoff j (d p) ∂μ) +
      (∫⁻ q, v q * expandingParabolicCutoff j (e q) ∂ν) ≤ B) :
    (∫⁻ p, w p ∂μ) + (∫⁻ q, v q ∂ν) ≤ B := by
  have hM : Monotone fun j ↦ ∫⁻ p, w p * expandingParabolicCutoff j (d p) ∂μ :=
    fun _ _ hij ↦ lintegral_mono_ae (hd₀.mono fun p hp ↦
      mul_le_mul_right (monotone_expandingParabolicCutoff hp hij) _)
  have hV : Monotone fun j ↦ ∫⁻ q, v q * expandingParabolicCutoff j (e q) ∂ν :=
    fun _ _ hij ↦ lintegral_mono_ae (he₀.mono fun q hq ↦
      mul_le_mul_right (monotone_expandingParabolicCutoff hq hij) _)
  have hMlim := tendsto_atTop_iSup hM
  have hVlim := tendsto_atTop_iSup hV
  rw [iSup_lintegral_mul_expandingParabolicCutoff μ w d hw hd hd₀] at hMlim
  rw [iSup_lintegral_mul_expandingParabolicCutoff ν v e hv he he₀] at hVlim
  exact le_of_tendsto (hMlim.add hVlim) (Eventually.of_forall h)

/-- The nonnegative defect density appearing in the two-dimensional
backward Gaussian formula, in material coordinates. The argument `N`
is the normal projection of position relative to the pole in a flow. -/
@[expose] public noncomputable def gaussianDefectIntegrand
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t₀ s : ℝ) (x H N : E) : ℝ :=
  Huisken1990.backwardGaussian 2 t₀ x s * ‖H + (2 * (t₀ - s))⁻¹ • N‖ ^ 2

/-- The two-dimensional heat kernel is jointly measurable in time and the
translated material position. -/
public theorem measurable_backwardGaussian_two
    {P E : Type*} [MeasurableSpace P] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    (t₀ : ℝ) {X : ℝ × P → E} (hX : Measurable X) :
    Measurable (fun z : ℝ × P ↦ Huisken1990.backwardGaussian 2 t₀ (X z) z.1) := by
  have hdim : -(((2 : ℕ) : ℝ) / 2) = -1 := by norm_num
  simp only [Huisken1990.backwardGaussian, hdim, Real.rpow_neg_one]
  fun_prop

/-- The integrated localized MCF inequality gives the uncut Gaussian mass
and spacetime defect bound, using the initial open-ball area-ratio bound.
The inner space-time integration is against the material measure kernel. -/
public theorem gaussian_mass_add_dissipation_le_of_cutoff_and_initial_ratio
    {P E : Type*} [MeasurableSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Kernel ℝ P) [IsSFiniteKernel μ]
    (X H N : ℝ × P → E) (hX : Measurable X) (hH : Measurable H) (hN : Measurable N)
    (y : E) {t t₀ D : ℝ} (ht : 0 ≤ t) (ht₀ : t < t₀) (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, μ 0 {p | ‖X (0, p) - y‖ < q} ≤ ENNReal.ofReal (D * Real.pi * q ^ 2)) :
    let Φ (s : ℝ) (p : P) := ENNReal.ofReal (Huisken1990.backwardGaussian 2 t₀ (X (s, p) - y) s)
    let W (s : ℝ) (p : P) := ENNReal.ofReal (gaussianDefectIntegrand t₀ s (X (s, p) - y) (H (s, p)) (N (s, p)))
    let d (s : ℝ) (p : P) := ‖X (s, p) - y‖ ^ 2 + 4 * s
    (∀ j,
      (∫⁻ p, Φ t p * expandingParabolicCutoff j (d t p) ∂(μ t)) +
        (∫⁻ s in Ioc 0 t, ∫⁻ p, W s p * expandingParabolicCutoff j (d s p) ∂(μ s)) ≤
      ∫⁻ p, Φ 0 p * expandingParabolicCutoff j (d 0 p) ∂(μ 0)) →
    (∫⁻ p, Φ t p ∂(μ t)) +
      (∫⁻ s in Ioc 0 t, ∫⁻ p, W s p ∂(μ s)) ≤ ENNReal.ofReal D := by
  intro Φ W d hCut
  have hmΦ : Measurable (Function.uncurry Φ) :=
    (measurable_backwardGaussian_two t₀ (hX.sub_const y)).ennreal_ofReal
  have hmW : Measurable (Function.uncurry W) := by
    change Measurable (fun z : ℝ × P ↦ ENNReal.ofReal
      (Huisken1990.backwardGaussian 2 t₀ (X z - y) z.1 * ‖H z + (2 * (t₀ - z.1))⁻¹ • N z‖ ^ 2))
    exact ((measurable_backwardGaussian_two t₀ (hX.sub_const y)).mul (by fun_prop)).ennreal_ofReal
  have hmd : Measurable (Function.uncurry d) := by
    change Measurable (fun z : ℝ × P ↦ ‖X z - y‖ ^ 2 + 4 * z.1)
    fun_prop
  have hmInit : Measurable (fun p : P ↦ X (0, p)) :=
    hX.comp (measurable_const.prodMk measurable_id)
  have hMap (q : ℝ) (hq : 0 < q) :
      (Measure.map (fun p : P ↦ X (0, p)) (μ 0)) (Metric.ball y q) ≤
        ENNReal.ofReal (D * Real.pi * q ^ 2) := by
    rw [Measure.map_apply hmInit Metric.isOpen_ball.measurableSet, show
      (fun p : P ↦ X (0, p)) ⁻¹' Metric.ball y q = {p | ‖X (0, p) - y‖ < q} from
        Set.ext fun p ↦ by simp [Metric.mem_ball, dist_eq_norm]]
    exact hInitial q hq
  have hGaussInit : (∫⁻ p, Φ 0 p ∂(μ 0)) ≤ ENNReal.ofReal D := by
    have hm : Measurable (fun x : E ↦ ENNReal.ofReal (Huisken1990.backwardGaussian 2 t₀ (x - y) 0)) :=
      ((measurable_backwardGaussian_two t₀ (P := E) (measurable_snd.sub_const y)).comp
        (measurable_const.prodMk measurable_id)).ennreal_ofReal
    have h := lintegral_backwardGaussian_two_le_of_area_ratio
      (Measure.map (fun p : P ↦ X (0, p)) (μ 0)) y (ht.trans_lt ht₀) hD hMap
    rw [lintegral_map hm hmInit] at h
    exact h
  let v := (volume.restrict (Ioc 0 t)) ⊗ₘ μ
  have hdPos (s : ℝ) (hs : 0 ≤ s) (p : P) : 0 ≤ d s p := by dsimp only [d]; positivity
  have hvPos : 0 ≤ᵐ[v] Function.uncurry d :=
    Measure.ae_compProd_of_ae_fst μ measurableSet_Ici
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ hs.1.le) |>.mono
        fun z hz ↦ hdPos z.1 hz z.2
  have hSlicePhi : Measurable (Φ t) := hmΦ.comp (measurable_const.prodMk measurable_id)
  have hSliceD : Measurable (d t) := hmd.comp (measurable_const.prodMk measurable_id)
  have hBound := lintegral_add_le_of_expandingParabolicCutoff (μ t) v (Φ t)
    (Function.uncurry W) (d t) (Function.uncurry d) hSlicePhi hmW hSliceD hmd
    (Eventually.of_forall (hdPos t ht)) hvPos (B := ENNReal.ofReal D) (fun j ↦ by
      rw [show (∫⁻ z, Function.uncurry W z * expandingParabolicCutoff j (Function.uncurry d z) ∂v) =
          ∫⁻ s in Ioc 0 t, ∫⁻ p, W s p * expandingParabolicCutoff j (d s p) ∂(μ s) from
        Measure.lintegral_compProd (hmW.mul ((measurable_expandingParabolicCutoff j).comp hmd))]
      refine (hCut j).trans (le_trans ?_ hGaussInit)
      apply lintegral_mono
      intro p
      simpa only [mul_one] using
        mul_le_mul_right (expandingParabolicCutoff_le_one (hdPos 0 le_rfl p) j) (Φ 0 p))
  rw [Measure.lintegral_compProd hmW] at hBound
  exact hBound

end LeanGeometry.Ilmanen1995
