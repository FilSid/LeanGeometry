module

public import LeanGeometry.MeanCurvatureFlow.Gaussian
public import LeanGeometry.Huisken1990.InducedMeasure

/-! # The change of variables from Huisken's Theorem 3.1 to Corollary 3.2

In equation (3), the material point stays fixed while both its position and
the time parameter change. All area measures below live on material space.
-/

namespace LeanGeometry.Huisken1990

open Set Function Filter MeasureTheory Matrix
open scoped Topology InnerProductSpace ENNReal

noncomputable section
namespace MaterialCoordinates
variable {m n : ℕ} {P E : Type*} [MeasurableSpace P] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (C : MaterialCoordinates m n P)

private theorem density_smul (F : P → E) {c : ℝ} (hc : 0 ≤ c)
    (i : Fin m) (x : Fin n → ℝ) :
    C.density (fun p ↦ c • F p) i x = c ^ n * C.density F i x := by
  let e : Fin n → (Fin n → ℝ) := fun i ↦ Pi.single i (1 : ℝ)
  let G := fun f : (Fin n → ℝ) → E ↦ Matrix.gram ℝ (fun j ↦ fderiv ℝ f x (e j))
  let f := F ∘ C.chart i
  change Real.sqrt (G (c • f)).det = c ^ n * Real.sqrt (G f).det
  have h : G (c • f) = c ^ 2 • G f := by
    ext j k
    simp only [G, Matrix.gram_apply, fderiv_const_smul_field, Pi.smul_apply,
      _root_.smul_apply, real_inner_smul_left, real_inner_smul_right,
      Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h, Matrix.det_smul, Fintype.card_fin, ← pow_mul, Nat.mul_comm, pow_mul,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hc _)]

/-- A positive ambient homothety scales material induced area by its
length factor to the power of the dimension of the immersed manifold. -/
public theorem inducedMeasure_smul (F : P → E) {c : ℝ} (hc : 0 ≤ c) :
    C.inducedMeasure (fun p ↦ c • F p) = ENNReal.ofReal (c ^ n) • C.inducedMeasure F := by
  let k := ENNReal.ofReal (c ^ n)
  have local_eq (i : Fin m) :
      C.chartMeasure (fun p ↦ c • F p) i = k • C.chartMeasure F i := by
    have hden : (fun x ↦ ENNReal.ofReal (C.density (fun p ↦ c • F p) i x)) =
        k • (fun x ↦ ENNReal.ofReal (C.density F i x)) := by
      funext x
      simp [k, C.density_smul F hc, ENNReal.ofReal_mul (pow_nonneg hc n)]
    rw [chartMeasure, chartMeasure, hden, withDensity_smul' k _ ENNReal.ofReal_ne_top,
      Measure.map_smul _ (C.embedding i).measurable.aemeasurable]
  ext1 s hs
  simp only [inducedMeasure, Measure.smul_apply, Measure.sum_apply _ hs, local_eq,
    Measure.restrict_smul, smul_eq_mul, ENNReal.tsum_mul_left]
  rfl
end MaterialCoordinates

section Curvature
variable {ι X E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Under a dilation of the tangent vectors, the Gram-dual tangent vectors
scale by the reciprocal factor. -/
public theorem dualTangent_smul (v : ι → E) {c : ℝ} (hc : c ≠ 0) (i : ι) :
    dualTangent (fun j ↦ c • v j) i = c⁻¹ • dualTangent v i := by
  let G := Matrix.gram ℝ v
  have hgram : Matrix.gram ℝ (fun j ↦ c • v j) = c ^ 2 • G := by
    ext j k
    simp [G, Matrix.gram_apply, real_inner_smul_left, real_inner_smul_right, pow_two, mul_assoc]
  have hinv : (c ^ 2 • G)⁻¹ = (c ^ 2)⁻¹ • G⁻¹ := by
    by_cases h : IsUnit G.det
    · let := invertibleOfNonzero (pow_ne_zero 2 hc)
      simpa only [invOf_eq_inv] using G.inv_smul (c ^ 2) h
    · have hd : G.det = 0 := not_not.mp (fun h' ↦ h (isUnit_iff_ne_zero.mpr h'))
      rw [Matrix.nonsing_inv_apply_not_isUnit G h, smul_zero]
      apply Matrix.nonsing_inv_apply_not_isUnit
      simp [hd]
  unfold dualTangent
  rw [hgram, hinv, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.smul_apply, smul_eq_mul, smul_smul, smul_smul]
  change ((c ^ 2)⁻¹ * G⁻¹ i j * c) • v j = (c⁻¹ * G⁻¹ i j) • v j
  congr 1
  field_simp [hc]

/-- The curvature of a positively dilated immersion uses the same unit normal
and the inverse length factor. -/
public theorem spatialChartMeanCurvature_smul (F N : X → E) {c : ℝ} (hc : 0 < c)
    (e : ι → X) (x : X) :
    spatialChartMeanCurvature (fun y ↦ c • F y) N e x = c⁻¹ * spatialChartMeanCurvature F N e x := by
  change spatialChartMeanCurvature (c • F) N e x = _
  simp only [spatialChartMeanCurvature, fderiv_const_smul_field, Pi.smul_apply,
    _root_.smul_apply, dualTangent_smul _ hc.ne', real_inner_smul_left, Finset.mul_sum]

end Curvature

namespace PaperRescaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P : Type*} {n m : ℕ}

/-- Original time as a function of the rescaled time in equation (3). -/
@[expose] public def materialTime (T s : ℝ) : ℝ := T - Real.exp (-2 * s)

/-- The spatial dilation in equation (3). -/
@[expose] public def scale (T s : ℝ) : ℝ := (Real.sqrt (2 * (T - materialTime T s)))⁻¹

/-- Rescaled immersion, with the material parametrization unchanged. -/
@[expose] public def position (T : ℝ) (F : ℝ → P → E) (s : ℝ) (p : P) : E :=
  scale T s • F (materialTime T s) p

/-- Under a positive dilation, scalar mean curvature has homogeneity minus one. -/
@[expose] public def meanCurvature (T : ℝ) (H : ℝ → P → ℝ) (s : ℝ) (p : P) : ℝ :=
  (scale T s)⁻¹ * H (materialTime T s) p

public theorem materialTime_lt (T s : ℝ) : materialTime T s < T := sub_lt_self T (Real.exp_pos _)

public theorem rescaledTime_materialTime (T s : ℝ) :
    -(Real.log (T - materialTime T s)) / 2 = s := by
  simp only [materialTime, sub_sub_cancel, Real.log_exp]
  ring

public theorem hasDerivAt_materialTime (T s : ℝ) :
    HasDerivAt (materialTime T) (2 * (T - materialTime T s)) s := by
  have h := (((hasDerivAt_id s).const_mul (-2 : ℝ)).exp).const_sub T
  unfold materialTime
  convert h using 1
  · rfl
  · simp; ring

public theorem scale_pos (T s : ℝ) : 0 < scale T s :=
  inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr (materialTime_lt T s))))

/-- The scalar called rescaled curvature in the formula is the curvature trace of
the dilated immersion in each material chart. -/
public theorem meanCurvature_eq_chart {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] [DecidableEq ι] (T s : ℝ) (F N : ℝ → P → E) (H : ℝ → P → ℝ)
    (c : X → P) (e : ι → X) (x : X)
    (hH : H (materialTime T s) (c x) =
      spatialChartMeanCurvature (F (materialTime T s) ∘ c) (N (materialTime T s) ∘ c) e x) :
    meanCurvature T H s (c x) =
      spatialChartMeanCurvature (position T F s ∘ c) (N (materialTime T s) ∘ c) e x := by
  change (scale T s)⁻¹ * H (materialTime T s) (c x) =
    spatialChartMeanCurvature (fun y ↦ scale T s • (F (materialTime T s) ∘ c) y) _ _ _
  rw [spatialChartMeanCurvature_smul _ _ (scale_pos T s), hH]

private theorem hasDerivAt_scale (T s : ℝ) : HasDerivAt (scale T) (scale T s) s := by
  let t := materialTime T s
  let u := 2 * (T - t)
  have hu : 0 < u := mul_pos (by norm_num) (sub_pos.mpr (materialTime_lt T s))
  have hs := Real.sqrt_pos.mpr hu
  have h := ((((hasDerivAt_materialTime T s).const_sub T).const_mul 2).sqrt hu.ne').inv hs.ne'
  apply h.congr_deriv
  change -(2 * -u / (2 * Real.sqrt u)) / Real.sqrt u ^ 2 = (Real.sqrt u)⁻¹
  rw [Real.sq_sqrt hu.le]
  field_simp [hu.ne', hs.ne']

/-- The actual trajectories of (3) satisfy (4) when the ordinary trajectories
move with velocity minus scalar curvature times the chosen normal. -/
public theorem hasDerivAt_position (T s : ℝ) (F N : ℝ → P → E) (H : ℝ → P → ℝ) (p : P)
    (hF : HasDerivAt (fun t ↦ F t p)
      ((-H (materialTime T s) p) • N (materialTime T s) p) (materialTime T s)) :
    HasDerivAt (fun v ↦ position T F v p)
      ((-meanCurvature T H s p) • N (materialTime T s) p + position T F s p) s := by
  let u := 2 * (T - materialTime T s)
  have hu : 0 < u := mul_pos (by norm_num) (sub_pos.mpr (materialTime_lt T s))
  have hs : scale T s * u = (scale T s)⁻¹ := by
    change (Real.sqrt u)⁻¹ * u = ((Real.sqrt u)⁻¹)⁻¹
    rw [inv_inv]
    field_simp [(Real.sqrt_pos.mpr hu).ne']
    nlinarith [Real.sq_sqrt hu.le]
  have h := (hasDerivAt_scale T s).smul (hF.scomp s (hasDerivAt_materialTime T s))
  apply h.congr_deriv
  simp only [meanCurvature, position, smul_smul, Function.comp_apply]
  rw [← hs]
  congr 2
  ring

private theorem scale_pow (T s : ℝ) (n : ℕ) :
    scale T s ^ n = (2 * (T - materialTime T s)) ^ (-((n : ℝ) / 2)) := by
  have hp := (mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr (materialTime_lt T s))).le
  rw [scale, inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp,
    Real.rpow_neg hp]
  congr 2
  ring

private theorem square_change (T s H a : ℝ) :
    ((scale T s)⁻¹ * H - scale T s * a)^2 =
      (2 * (T - materialTime T s)) * (H - (2 * (T - materialTime T s))⁻¹ * a)^2 := by
  let u := 2 * (T - materialTime T s)
  have hu : 0 < u := mul_pos (by norm_num) (sub_pos.mpr (materialTime_lt T s))
  have hs : Real.sqrt u * u⁻¹ = (Real.sqrt u)⁻¹ := by
    field_simp [hu.ne', (Real.sqrt_pos.mpr hu).ne']
    nlinarith [Real.sq_sqrt hu.le]
  change (((Real.sqrt u)⁻¹)⁻¹ * H - (Real.sqrt u)⁻¹ * a)^2 = u * (H - u⁻¹ * a)^2
  rw [inv_inv, ← hs, mul_assoc, ← mul_sub, mul_pow, Real.sq_sqrt hu.le]

variable [MeasurableSpace P]

/-- Gaussian-area normalization under (3), tested against any material scalar.
The dimensional factor is constant in rescaled time. -/
private theorem integral_change (T s : ℝ) (n : ℕ) (F : P → E) (μ : Measure P) (q : P → ℝ) :
    ∫ p, rescaledGaussian (scale T s • F p) * q p
      ∂(ENNReal.ofReal (scale T s ^ n) • μ) =
      ((2 * Real.pi) ^ (-((n : ℝ) / 2)))⁻¹ *
        ∫ p, backwardGaussian n T (F p) (materialTime T s) * q p ∂μ := by
  let K := (2 * Real.pi) ^ (-((n : ℝ) / 2))
  have hK : K ≠ 0 := (Real.rpow_pos_of_pos (mul_pos (by norm_num) Real.pi_pos) _).ne'
  rw [integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg (scale_pos T s).le n),
    smul_eq_mul, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  have hg := backwardGaussian_mul_area_eq_rescaled n (materialTime_lt T s) (F p) 1
  simp only [mul_one, ← scale_pow] at hg
  change _ = K⁻¹ * (backwardGaussian n T (F p) (materialTime T s) * q p)
  change backwardGaussian n T (F p) (materialTime T s) = K * (rescaledGaussian (scale T s • F p) * scale T s ^ n) at hg
  rw [hg]
  field_simp [hK]

/-- Theorem 3.1 at the original time implies Corollary 3.2 at the corresponding
rescaled time. The two measures are the induced measures of the actual
immersions, computed in the same material coordinates. -/
public theorem hasDerivAt_rescaledArea_of_original (C : MaterialCoordinates m n P)
    (T s : ℝ) (F N : ℝ → P → E) (H : ℝ → P → ℝ)
    (h31 : HasDerivAt
      (fun t ↦ ∫ p, backwardGaussian n T (F t p) t ∂(C.inducedMeasure (F t)))
      (-(∫ p, backwardGaussian n T (F (materialTime T s) p) (materialTime T s) *
        (H (materialTime T s) p - (2 * (T - materialTime T s))⁻¹ *
          ⟪F (materialTime T s) p, N (materialTime T s) p⟫_ℝ)^2
        ∂(C.inducedMeasure (F (materialTime T s))))) (materialTime T s)) :
    HasDerivAt
      (fun v ↦ ∫ p, rescaledGaussian (position T F v p)
        ∂(C.inducedMeasure (position T F v)))
      (-(∫ p, rescaledGaussian (position T F s p) *
        (meanCurvature T H s p - ⟪position T F s p, N (materialTime T s) p⟫_ℝ)^2
        ∂(C.inducedMeasure (position T F s)))) s := by
  let K := ((2 * Real.pi) ^ (-((n : ℝ) / 2)))⁻¹
  let t := materialTime T s
  let D := fun p ↦ (H t p - (2 * (T - t))⁻¹ * ⟪F t p, N t p⟫_ℝ)^2
  have change_measure (v : ℝ) :
      C.inducedMeasure (position T F v) =
        ENNReal.ofReal (scale T v ^ n) • C.inducedMeasure (F (materialTime T v)) :=
    C.inducedMeasure_smul _ (scale_pos T v).le
  have weighted (v : ℝ) (q : P → ℝ) :
      ∫ p, rescaledGaussian (position T F v p) * q p ∂(C.inducedMeasure (position T F v)) =
        K * ∫ p, backwardGaussian n T (F (materialTime T v) p) (materialTime T v) * q p
          ∂(C.inducedMeasure (F (materialTime T v))) := by
    rw [change_measure]
    exact integral_change T v n _ _ q
  have hmass (v : ℝ) := weighted v (fun _ ↦ 1)
  simp only [mul_one] at hmass
  have hd := ((h31.comp s (hasDerivAt_materialTime T s)).const_mul K).congr_of_eventuallyEq
    (Eventually.of_forall hmass)
  apply hd.congr_deriv
  let d := 2 * (T - t)
  have hdef (p : P) :
      (meanCurvature T H s p - ⟪position T F s p, N t p⟫_ℝ)^2 = d * D p := by
    simpa only [meanCurvature, position, real_inner_smul_left, d, D, t] using
      square_change T s (H t p) ⟪F t p, N t p⟫_ℝ
  change K * ((-(∫ p, backwardGaussian n T (F t p) t * D p ∂(C.inducedMeasure (F t)))) * d) =
    -(∫ p, rescaledGaussian (position T F s p) *
      (meanCurvature T H s p - ⟪position T F s p, N t p⟫_ℝ)^2 ∂(C.inducedMeasure (position T F s)))
  simp_rw [hdef, mul_left_comm (rescaledGaussian _) d]
  rw [integral_const_mul, weighted s D]
  ring

end PaperRescaling
end
end LeanGeometry.Huisken1990
