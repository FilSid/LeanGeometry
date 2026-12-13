module

public import LeanGeometry.Ilmanen1995.MaterialCurvatureRadonMeasure
public import LeanGeometry.Ilmanen1995.PreterminalImmersedSlice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Actual material curvature energy on a parabolically translated window -/

namespace LeanGeometry.Ilmanen1995

open Function Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "Model" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)
local notation "basis" => Module.Basis.finTwoProd ℝ

variable {M E : Type*} [MeasurableSpace M] [NormedAddCommGroup E]

/-- The original-time material curvature integral on an open ambient
ball, as used in the curvature-cylinder estimate. -/
@[expose] public noncomputable def materialCurvatureBallEnergy
    (F : ℝ × M → E) (μ : ℝ → Measure M) (A₂ : ℝ × M → ℝ)
    (y : E) (r s : ℝ) : ℝ :=
  ∫ x in (fun x ↦ F (s,x)) ⁻¹' Metric.ball y r, A₂ (s,x) ∂(μ s)

/-- The norm-sublevel form used by the curvature cylinder is the
preimage of the same open ball. -/
public theorem materialCurvatureBallEnergy_eq_norm_sub_lt
    (F : ℝ × M → E) (μ : ℝ → Measure M) (A₂ : ℝ × M → ℝ) (y : E) (r s : ℝ) :
    materialCurvatureBallEnergy F μ A₂ y r s =
      ∫ x in {x | ‖F (s,x) - y‖ < r}, A₂ (s,x) ∂(μ s) := by
  have hBall : (fun x ↦ F (s,x)) ⁻¹' Metric.ball y r = {x | ‖F (s,x) - y‖ < r} := by
    ext x
    change dist (F (s,x)) y < r ↔ ‖F (s,x) - y‖ < r
    rw [dist_eq_norm]
  rw [materialCurvatureBallEnergy, hBall]

/-- The original-time material integral corresponding to an origin
open ball of radius `R` at parabolic time `t`. In dimension two the
spatial scale factors cancel on every material sheet. -/
@[expose] public noncomputable def parabolicMaterialCurvatureBallEnergy
    (F : ℝ × M → E) (μ : ℝ → Measure M) (A₂ : ℝ × M → ℝ)
    (y : E) (s scale R t : ℝ) : ℝ :=
  materialCurvatureBallEnergy F μ A₂ y (scale * R) (s + scale ^ 2 * t)

/-- The real time integral of the rescaled energy carries precisely the
inverse squared scale, from the affine change of time alone. -/
public theorem intervalIntegral_parabolicMaterialCurvatureBallEnergy
    (F : ℝ × M → E) (μ : ℝ → Measure M) (A₂ : ℝ × M → ℝ) (y : E)
    (s : ℝ) {scale : ℝ} (hScale : 0 < scale) (R a b : ℝ) :
    (∫ t in a..b, parabolicMaterialCurvatureBallEnergy F μ A₂ y s scale R t) =
      (scale ^ 2)⁻¹ * ∫ u in (s + scale ^ 2 * a)..(s + scale ^ 2 * b),
        materialCurvatureBallEnergy F μ A₂ y (scale * R) u := by
  simpa only [parabolicMaterialCurvatureBallEnergy, smul_eq_mul] using
    (intervalIntegral.integral_comp_add_mul (materialCurvatureBallEnergy F μ A₂ y (scale * R))
      (a := a) (b := b) (pow_ne_zero 2 hScale.ne') s)

/-- Original-time interval integrability transfers to the parabolic
window including its translated endpoints. -/
public theorem intervalIntegrable_parabolicMaterialCurvatureBallEnergy
    (F : ℝ × M → E) (μ : ℝ → Measure M) (A₂ : ℝ × M → ℝ) (y : E)
    (s : ℝ) {scale : ℝ} (hScale : 0 < scale) (R a b : ℝ)
    (h : IntervalIntegrable (materialCurvatureBallEnergy F μ A₂ y (scale * R)) volume
      (s + scale ^ 2 * a) (s + scale ^ 2 * b)) :
    IntervalIntegrable (parabolicMaterialCurvatureBallEnergy F μ A₂ y s scale R) volume a b := by
  have hc : scale ^ 2 ≠ 0 := pow_ne_zero 2 hScale.ne'
  have h' := (h.comp_add_right s).comp_mul_left (c := scale ^ 2)
  rw [add_sub_cancel_left, add_sub_cancel_left, mul_div_cancel_left₀ _ hc,
    mul_div_cancel_left₀ _ hc] at h'
  change IntervalIntegrable (fun t ↦ materialCurvatureBallEnergy F μ A₂ y (scale * R)
    (s + scale ^ 2 * t)) volume a b
  simpa only [add_comm s] using h'

/-- A normalized physical curvature-cylinder estimate passes to any
translated rescaled window of matching squared radius. The hypothesis
is the average bound on the original interval ending at the physical
time corresponding to the right endpoint. -/
public theorem intervalIntegral_parabolicMaterialCurvatureBallEnergy_le_of_cylinder
    (F : ℝ × M → E) (μ : ℝ → Measure M) (A₂ : ℝ × M → ℝ) (y : E)
    (s : ℝ) {scale : ℝ} (hScale : 0 < scale) {R a b C : ℝ}
    (hR : 0 < R) (hWidth : b - a = R ^ 2)
    (hCylinder : ((scale * R) ^ 2)⁻¹ *
      (∫ u in (s + scale ^ 2 * b - (scale * R) ^ 2)..(s + scale ^ 2 * b),
        materialCurvatureBallEnergy F μ A₂ y (scale * R) u) ≤ C) :
    (∫ t in a..b, parabolicMaterialCurvatureBallEnergy F μ A₂ y s scale R t) ≤ (b - a) * C := by
  have hStart : s + scale ^ 2 * b - (scale * R) ^ 2 = s + scale ^ 2 * a := by
    rw [mul_pow, ← hWidth]
    ring
  have hρ : 0 < (scale * R) ^ 2 := sq_pos_of_pos (mul_pos hScale hR)
  have hScaleSq : 0 < scale ^ 2 := sq_pos_of_pos hScale
  let V := ∫ u in (s + scale ^ 2 * a)..(s + scale ^ 2 * b),
      materialCurvatureBallEnergy F μ A₂ y (scale * R) u
  rw [hStart] at hCylinder
  have hV : ((scale * R) ^ 2)⁻¹ * V ≤ C := hCylinder
  have hV' : V ≤ (scale * R) ^ 2 * C := by
    rw [← div_eq_inv_mul, div_le_iff₀ hρ, mul_comm C] at hV
    exact hV
  rw [intervalIntegral_parabolicMaterialCurvatureBallEnergy F μ A₂ y s hScale R a b]
  change (scale ^ 2)⁻¹ * V ≤ _
  rw [← div_eq_inv_mul, div_le_iff₀ hScaleSq, hWidth]
  simpa only [mul_pow, mul_assoc, mul_left_comm, mul_comm] using hV'

/-- In particular, a physical cylinder ending at `s - scale²`
controls the translated rescaled window ending at `-1`. -/
public theorem intervalIntegral_parabolicMaterialCurvatureBallEnergy_ending_neg_one_le
    (F : ℝ × M → E) (μ : ℝ → Measure M) (A₂ : ℝ × M → ℝ) (y : E)
    (s : ℝ) {scale : ℝ} (hScale : 0 < scale) {R C : ℝ} (hR : 0 < R)
    (hCylinder : ((scale * R) ^ 2)⁻¹ *
      (∫ u in (s - scale ^ 2 - (scale * R) ^ 2)..(s - scale ^ 2),
        materialCurvatureBallEnergy F μ A₂ y (scale * R) u) ≤ C) :
    (∫ t in (-1 - R ^ 2)..(-1), parabolicMaterialCurvatureBallEnergy F μ A₂ y s scale R t) ≤ R ^ 2 * C := by
  have hWidth : (-1 : ℝ) - (-1 - R ^ 2) = R ^ 2 := by ring
  have hEnd : s + scale ^ 2 * (-1) = s - scale ^ 2 := by ring
  simpa only [hWidth] using
    intervalIntegral_parabolicMaterialCurvatureBallEnergy_le_of_cylinder
      F μ A₂ y s hScale hR hWidth (by rwa [hEnd])

variable [TopologicalSpace M] [ChartedSpace Plane M] [OpensMeasurableSpace M]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace ProperImmersedSurfaceSlice

omit [OpensMeasurableSpace M] [MeasurableSpace E] [BorelSpace E] in
/-- A curvature field specified in every native chart equals the genuine
squared second fundamental form of that material slice. -/
public theorem secondFundamentalSq_eq_of_chart_formula
    (S : ProperImmersedSurfaceSlice M E) (A : M → ℝ)
    (hA : ∀ i z, z ∈ (S.charts i).target →
      A (S.inverse i z) = chartSecondFundamentalSq (S.position ∘ S.inverse i) basis z) :
    S.secondFundamentalSq = A := by
  funext x
  obtain ⟨i, hx⟩ := S.cover x
  let z := S.charts i x
  have hz : z ∈ (S.charts i).target := (S.charts i).map_source hx
  have hInv : S.inverse i z = x := (S.inverse_eq i hz).trans ((S.charts i).left_inv hx)
  have h := hA i z hz
  rw [hInv] at h
  exact (S.secondFundamentalSq_eq_chart hx).trans h.symm

/-- On an origin open ball the actual zoom curvature measure equals the
original measure on the matching physical open ball. -/
public theorem curvatureEnergyMeasure_ball_origin_parabolicZoom
    (S : ProperImmersedSurfaceSlice M E) (y : E) {scale : ℝ} (hScale : 0 < scale) (R : ℝ) :
    (S.parabolicZoom y hScale).curvatureEnergyMeasure (Metric.ball 0 R) =
      S.curvatureEnergyMeasure (Metric.ball y (scale * R)) := by
  have hZ : Measurable (fun z : E ↦ scale⁻¹ • (z - y)) :=
    (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  have hPre : (fun z : E ↦ scale⁻¹ • (z - y)) ⁻¹' Metric.ball 0 R =
      Metric.ball y (scale * R) :=
    preimage_ball_parabolicMaterialPosition y 0 hScale 0 R (fun z : ℝ × E ↦ z.2)
  rw [S.curvatureEnergyMeasure_parabolicZoom y hScale, Measure.map_apply hZ measurableSet_ball, hPre]

/-- The real zoomed open-ball curvature energy agrees with the matching
real original open-ball energy. -/
public theorem curvatureEnergyMeasure_real_ball_origin_parabolicZoom
    (S : ProperImmersedSurfaceSlice M E) (y : E) {scale : ℝ} (hScale : 0 < scale) (R : ℝ) :
    (S.parabolicZoom y hScale).curvatureEnergyMeasure.real (Metric.ball 0 R) =
      S.curvatureEnergyMeasure.real (Metric.ball y (scale * R)) :=
  congrArg ENNReal.toReal (S.curvatureEnergyMeasure_ball_origin_parabolicZoom y hScale R)

/-- Exact identification of the time integrand with the measured
zoomed slice when its area, position, and actual chart curvature
agree with the original-time flow data. -/
public theorem curvatureEnergyMeasure_real_ball_origin_parabolicZoom_eq_materialEnergy
    (S : ProperImmersedSurfaceSlice M E)
    (F : ℝ × M → E) (μ : ℝ → Measure M) (A₂ : ℝ × M → ℝ) (y : E)
    (s : ℝ) {scale : ℝ} (hScale : 0 < scale) (R t : ℝ)
    (hPos : S.position = fun x ↦ F (s + scale ^ 2 * t,x))
    (hArea : S.area = μ (s + scale ^ 2 * t))
    (hA : ∀ i z, z ∈ (S.charts i).target →
      A₂ (s + scale ^ 2 * t,S.inverse i z) =
        chartSecondFundamentalSq (S.position ∘ S.inverse i) basis z) :
    (S.parabolicZoom y hScale).curvatureEnergyMeasure.real (Metric.ball 0 R) =
      parabolicMaterialCurvatureBallEnergy F μ A₂ y s scale R t := by
  have hCurv := S.secondFundamentalSq_eq_of_chart_formula (fun x ↦ A₂ (s + scale ^ 2 * t,x)) hA
  rw [S.curvatureEnergyMeasure_real_ball_origin_parabolicZoom y hScale,
    S.curvatureEnergyMeasure_real_ball, hCurv, hPos, hArea]
  rfl

/-- The time integral of actual zoomed curvature measures is the
original material curvature-cylinder integral with the inverse
squared time scale. The slice conditions need only hold on the closed
interval being integrated. -/
public theorem intervalIntegral_curvatureEnergyMeasure_real_ball_origin_parabolicZoom
    (S : ℝ → ProperImmersedSurfaceSlice M E)
    (F : ℝ × M → E) (μ : ℝ → Measure M) (A₂ : ℝ × M → ℝ) (y : E)
    (s : ℝ) {scale : ℝ} (hScale : 0 < scale) (R a b : ℝ)
    (hPos : ∀ t ∈ uIcc a b, (S t).position = fun x ↦ F (s + scale ^ 2 * t,x))
    (hArea : ∀ t ∈ uIcc a b, (S t).area = μ (s + scale ^ 2 * t))
    (hA : ∀ t ∈ uIcc a b, ∀ i z, z ∈ ((S t).charts i).target →
      A₂ (s + scale ^ 2 * t,(S t).inverse i z) =
        chartSecondFundamentalSq ((S t).position ∘ (S t).inverse i) basis z) :
    (∫ t in a..b, ((S t).parabolicZoom y hScale).curvatureEnergyMeasure.real (Metric.ball 0 R)) =
      (scale ^ 2)⁻¹ * ∫ u in (s + scale ^ 2 * a)..(s + scale ^ 2 * b),
        materialCurvatureBallEnergy F μ A₂ y (scale * R) u := by
  calc
    _ = ∫ t in a..b, parabolicMaterialCurvatureBallEnergy F μ A₂ y s scale R t :=
      intervalIntegral.integral_congr fun t ht ↦
        (S t).curvatureEnergyMeasure_real_ball_origin_parabolicZoom_eq_materialEnergy F μ A₂ y s hScale R t
          (hPos t ht) (hArea t ht) (hA t ht)
    _ = _ := intervalIntegral_parabolicMaterialCurvatureBallEnergy F μ A₂ y s hScale R a b

omit [OpensMeasurableSpace M] in
/-- The curvature field and kernel of a smoothly reconstructed
preterminal slice give exactly the measured origin-ball energy at
the prescribed parabolic time. The chart premises are those of the
material curvature-cylinder theorem. -/
public theorem parabolicMaterialCurvatureBallEnergy_eq_preterminalImmersedSlice
    [T2Space M] [LocallyCompactSpace M] [BorelSpace M]
    {I : Set ℝ} (hI : IsOpen I) {T : ℝ} (hWin : Ico 0 T ⊆ I)
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ i, (a i).source) = univ)
    (hChart : ∀ i, ContMDiffOn Model Model ∞ (a i).symm (a i).target)
    (p : ℕ → Plane → M) (hp : ∀ i, Measurable (p i))
    (hInv : ∀ i, EqOn (p i) (a i).symm (a i).target)
    (ha : ∀ i j, ContDiffOn ℝ 2 ((a i).symm.trans (a j)) ((a i).symm.trans (a j)).source)
    (F : ℝ × M → E)
    (hTrack : ∀ u ∈ Ico 0 T, IsProperMap (fun q : Icc (0 : ℝ) u × M ↦ (q.1, F (q.1,q.2))))
    (hF : ∀ i, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1,p i z.2)) (I ×ˢ (a i).target))
    (hFrame : ∀ i z, z ∈ I ×ˢ (a i).target →
      LinearIndependent ℝ (fun j ↦ fderiv ℝ (fun w : ℝ × Plane ↦ F (w.1,p i w.2)) z (0,frame j)))
    (μ : ℝ → Measure M)
    (hμ : ∀ u ∈ I, ∀ i, (μ u).restrict (a i).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (u,p i z)) (a i).target)).map (p i))
    (A₂ : ℝ × M → ℝ)
    (hA : ∀ i u z, u ∈ I → z ∈ (a i).target →
      A₂ (u,p i z) = chartSecondFundamentalSq (fun w ↦ F (u,p i w)) basis z)
    (y : E) (s : ℝ) {scale : ℝ} (hScale : 0 < scale) (R t : ℝ)
    (ht : s + scale ^ 2 * t ∈ Ico 0 T) :
    let S := preterminalImmersedSlice hI hWin a hCover hChart p hp hInv ha F hTrack hF hFrame μ hμ ht
    (S.parabolicZoom y hScale).curvatureEnergyMeasure.real (Metric.ball 0 R) =
      parabolicMaterialCurvatureBallEnergy F μ A₂ y s scale R t := by
  let S := preterminalImmersedSlice hI hWin a hCover hChart p hp hInv ha F hTrack hF hFrame μ hμ ht
  exact S.curvatureEnergyMeasure_real_ball_origin_parabolicZoom_eq_materialEnergy F μ A₂ y s hScale R t
    rfl rfl (fun i z hz ↦ hA i _ z (hWin ht) hz)

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
