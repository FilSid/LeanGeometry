module

public import LeanGeometry.Ilmanen1995.VagueTimeExtraction
public import LeanGeometry.Ilmanen1995.BrakkeTestSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transfer of localized slope bounds to parabolic rescalings -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped CompactlySupported ContDiff ENNReal InnerProductSpace NNReal Topology

/-- Ambient gradients under the inverse spatial zoom. -/
public theorem gradient_comp_inverse_spatial_zoom {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (y x : E) (a : ℝ) {f : E → ℝ} (hf : DifferentiableAt ℝ f (a⁻¹ • (x - y))) :
    gradient (fun z ↦ f (a⁻¹ • (z - y))) x = a⁻¹ • gradient f (a⁻¹ • (x - y)) := by
  have ha : HasFDerivAt (fun z : E ↦ a⁻¹ • (z - y))
      (a⁻¹ • ContinuousLinearMap.id ℝ E) x := ((hasFDerivAt_id x).sub_const y).const_smul _
  have hd := hf.hasFDerivAt.comp x ha
  apply (InnerProductSpace.toDual ℝ E).injective
  ext v
  rw [toDual_gradient]
  change fderiv ℝ (f ∘ (fun z ↦ a⁻¹ • (z - y))) x v = _
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, InnerProductSpace.toDual_apply_apply, real_inner_smul_left, inner_gradient_left]
  exact smul_eq_mul _ _

/-- Physical localized endpoint bounds of the form `A B (t₂-t₁)`,
with `A` a squared-gradient bound and `B` a support-mass bound, supply the
uniform slopes for the zoomed area tests. The gradient factor
`scale⁻²` cancels the area bound's `scale²`; the time and area Jacobians
cancel in the endpoint difference. -/
public theorem exists_uniform_rescaled_squaredCutoff_upperSlope_of_localized_area_slope
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {I : Set ℝ} (hI : OrdConnected I) (μ : ℝ → Measure E) (y : E) (s : ℝ)
    {D : ℝ} (hD : 0 ≤ D)
    (harea : ∀ t ∈ I, ∀ x : E, ∀ r > 0,
      μ t (Metric.ball x r) ≤ ENNReal.ofReal (D * Real.pi * r ^ 2))
    (hPhysical : ∀ (χ : C_c(E, ℝ)), ContDiff ℝ 2 χ →
      ∀ (K : Set E), MeasurableSet K → support χ ⊆ K →
      ∀ (A B : ℝ≥0) (a b : ℝ), a ∈ I → b ∈ I → a ≤ b →
        (∀ x ∈ K, ‖gradient χ x‖ ^ 2 ≤ A) → (∀ t ∈ Ioo a b, μ t K ≤ B) →
        (∫ x, χ x ^ 2 ∂(μ b)) - (∫ x, χ x ^ 2 ∂(μ a)) ≤ (A : ℝ) * B * (b - a))
    (scales : ℕ → ℝ) (hpos : ∀ j, 0 < scales j) :
    ∀ (ψ : C_c(E, ℝ)), ContDiff ℝ 2 ψ → ∃ L : ℝ≥0,
      ∀ j (a b : ℝ), a < 0 → b < 0 → a ≤ b →
        s + scales j ^ 2 * a ∈ I → s + scales j ^ 2 * b ∈ I →
        (∫ x, ψ x ^ 2 ∂(parabolicAreaFlowRescale y s (scales j) μ b)) -
          (∫ x, ψ x ^ 2 ∂(parabolicAreaFlowRescale y s (scales j) μ a)) ≤ (L : ℝ) * (b - a) := by
  intro ψ hψ
  obtain ⟨R, hR, hsupport⟩ := ψ.hasCompactSupport.isBounded.subset_ball_lt 0 (0 : E)
  have hGrad : Continuous (gradient (ψ : E → ℝ)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hψ.continuous_fderiv (by norm_num))
  obtain ⟨N,hN⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hGrad.continuousOn
  let G := max 0 N
  let L : ℝ≥0 := Real.toNNReal (D * Real.pi * R ^ 2 * G ^ 2)
  have hL : (L : ℝ) = D * Real.pi * R ^ 2 * G ^ 2 :=
    Real.coe_toNNReal _ (by positivity)
  refine ⟨L, fun j a b _ _ hab ha hb ↦ ?_⟩
  let k : ℝ := scales j
  have hk : 0 < k := hpos j
  let f (x : E) := k⁻¹ • (x-y)
  let e : E ≃ₜ E := (Homeomorph.addRight (-y)).trans
    (Homeomorph.smulOfNeZero k⁻¹ (inv_ne_zero hk.ne'))
  have he (x : E) : e x = f x := by simp [e, f, sub_eq_add_neg]
  have hfe : f = e := funext fun x ↦ (he x).symm
  let χ : C_c(E, ℝ) :=
    ⟨⟨ψ ∘ f, ψ.continuous.comp (continuous_const.smul (continuous_id.sub continuous_const))⟩,
      by change HasCompactSupport (ψ ∘ f); rw [hfe]; exact ψ.hasCompactSupport.comp_homeomorph e⟩
  have hχ : ContDiff ℝ 2 χ :=
    hψ.comp ((contDiff_id.sub contDiff_const).const_smul _)
  let K := Metric.ball y (k * R)
  have hball (x : E) : f x ∈ Metric.ball 0 R ↔ x ∈ K := by
    simp only [K, Metric.mem_ball, dist_zero_right, f]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk), inv_mul_lt_iff₀ hk, dist_eq_norm]
  have hS : support χ ⊆ K := by
    intro x hx
    apply (hball x).mp
    exact hsupport (subset_tsupport ψ hx)
  let A : ℝ≥0 := Real.toNNReal (k⁻¹ ^ 2 * G ^ 2)
  let B : ℝ≥0 := Real.toNNReal (D * Real.pi * (k * R) ^ 2)
  have hAeq : (A : ℝ) = k⁻¹ ^ 2 * G ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hBeq : (B : ℝ) = D * Real.pi * (k * R) ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hAB : (A : ℝ) * B = L := by
    rw [hAeq, hBeq, hL]
    field_simp [hk.ne']
  have hA (x : E) (hx : x ∈ K) : ‖gradient χ x‖ ^ 2 ≤ A := by
    change ‖gradient (fun z ↦ ψ (k⁻¹ • (z-y))) x‖ ^ 2 ≤ A
    have hd : DifferentiableAt ℝ (ψ : E → ℝ) (k⁻¹ • (x-y)) :=
      (hψ.differentiable (by norm_num)).differentiableAt
    rw [gradient_comp_inverse_spatial_zoom y x k hd, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hk), mul_pow, hAeq]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hx' : f x ∈ Metric.closedBall 0 R := Metric.ball_subset_closedBall ((hball x).mpr hx)
    exact pow_le_pow_left₀ (norm_nonneg _) ((hN (f x) hx').trans (le_max_right _ _)) _
  let ta := s + k ^ 2 * a
  let tb := s + k ^ 2 * b
  have htab : ta ≤ tb := by
    have h := mul_le_mul_of_nonneg_left hab (sq_nonneg k)
    dsimp [ta,tb]
    linarith only [h]
  have hB (t : ℝ) (ht : t ∈ Ioo ta tb) : μ t K ≤ B := by
    change μ t (Metric.ball y (k * R)) ≤ ENNReal.ofReal (D * Real.pi * (k * R) ^ 2)
    exact harea t (hI.out ha hb ⟨ht.1.le, ht.2.le⟩) y _ (mul_pos hk hR)
  have hPhys := hPhysical χ hχ K Metric.isOpen_ball.measurableSet hS A B ta tb ha hb htab hA hB
  have hDiff : tb - ta = k ^ 2 * (b-a) := by dsimp [tb,ta]; ring
  rw [hAB,hDiff] at hPhys
  have hTest (t : ℝ) :
      (∫ x, ψ x ^ 2 ∂(parabolicAreaFlowRescale y s k μ t)) =
        k⁻¹ ^ 2 * ∫ x, χ x ^ 2 ∂(μ (s + k ^ 2 * t)) := by
    rw [parabolicAreaFlowRescale]
    have hc : Continuous (fun z : E ↦ ψ z ^ 2) := ψ.continuous.pow 2
    exact integral_parabolicAreaRescale y k _ hc
  have hh :
      (∫ x, ψ x ^ 2 ∂(parabolicAreaFlowRescale y s k μ b)) -
        (∫ x, ψ x ^ 2 ∂(parabolicAreaFlowRescale y s k μ a)) ≤ (L : ℝ) * (b-a) := by
    rw [hTest b, hTest a, ← mul_sub]
    calc
      _ ≤ k⁻¹ ^ 2 * ((L : ℝ) * (k ^ 2 * (b-a))) := mul_le_mul_of_nonneg_left hPhys (sq_nonneg _)
      _ = _ := by field_simp [hk.ne']
  simpa only [k, mul_sub] using hh


/-- A physical localized first-variation slope bound and a uniform area
ratio yield weak area blowups on all negative times. The convergence is
along a subsequence of the prescribed zooms and the limiting slices
retain the same area bound. -/
public theorem exists_weakAreaBlowupAt_of_localized_area_slope
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {I : Set ℝ} (hI : OrdConnected I) (μ : ℝ → Measure E) (y : E) {s δ D : ℝ}
    (hδ : 0 < δ) (hwindow : Ioo (s - δ) s ⊆ I) (hD : 0 ≤ D)
    (harea : ∀ t ∈ I, ∀ x : E, ∀ r > 0,
      μ t (Metric.ball x r) ≤ ENNReal.ofReal (D * Real.pi * r ^ 2))
    (hPhysical : ∀ (χ : C_c(E, ℝ)), ContDiff ℝ 2 χ →
      ∀ (K : Set E), MeasurableSet K → support χ ⊆ K →
      ∀ (A B : ℝ≥0) (a b : ℝ), a ∈ I → b ∈ I → a ≤ b →
        (∀ x ∈ K, ‖gradient χ x‖ ^ 2 ≤ A) → (∀ t ∈ Ioo a b, μ t K ≤ B) →
        (∫ x, χ x ^ 2 ∂(μ b)) - (∫ x, χ x ^ 2 ∂(μ a)) ≤ (A : ℝ) * B * (b - a))
    (scales : ℕ → ℝ) (hpos : ∀ j, 0 < scales j) (hzero : Tendsto scales atTop (𝓝 0)) :
    ∃ (ν : ℝ → Measure E) (φ : ℕ → ℕ), StrictMono φ ∧ IsWeakAreaBlowupAt I μ y s ν ∧
      ∀ t < 0, VagueMeasureTendsto
        (fun j ↦ parabolicAreaFlowRescale y s (scales (φ j)) μ t) atTop (ν t) ∧
        ∀ (x : E) (r : ℝ), 0 < r →
          ν t (Metric.ball x r) ≤ ENNReal.ofReal (D * Real.pi * r ^ 2) := by
  exact exists_weakAreaBlowupAt_of_smooth_squaredCutoff_upperSlope μ y hδ hwindow harea
    scales hpos hzero
    (exists_uniform_rescaled_squaredCutoff_upperSlope_of_localized_area_slope hI μ y s hD harea
      hPhysical scales hpos)

end LeanGeometry.Ilmanen1995
