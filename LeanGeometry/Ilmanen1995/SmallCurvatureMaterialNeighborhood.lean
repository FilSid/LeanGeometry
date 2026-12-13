module

public import LeanGeometry.Ilmanen1995.VagueCurvatureBudget
public import LeanGeometry.Ilmanen1995.VagueLocalMassBounds
public import LeanGeometry.Ilmanen1995.MaterialLipschitzImageCover
public import LeanGeometry.Ilmanen1995.MaterialCurvatureRadonMeasure
import LeanGeometry.Ilmanen1995.NormalizedGaussianOscillation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Small curvature neighborhoods on actual immersed slices -/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory Set
open scoped ENNReal

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Below a limiting curvature atom threshold, one closed ball gives
strict slack simultaneously for the limit and the approximating slices.
The support of the limiting mass supplies actual material centers on
those same slices; their curvature balls fit inside the fixed ball. -/
public theorem exists_smallCurvature_material_neighborhood
    (S : ℕ → ProperImmersedSurfaceSlice M E) (W : Measure (SurfaceVarifoldPoint E))
    [IsFiniteMeasureOnCompacts W] (Λ : Measure E) [Λ.OuterRegular]
    (hV : VagueMeasureTendsto (fun j ↦ (S j).varifold) atTop W)
    (hA : VagueMeasureTendsto (fun j ↦ (S j).curvatureEnergyMeasure) atTop Λ)
    {x : E} (hx : x ∈ (surfaceVarifoldMass W).support) {ε : ℝ≥0∞} (hSmall : Λ {x} < ε) :
    ∃ r : ℝ, 0 < r ∧ ∃ b : ℝ≥0∞, b < ε ∧ Λ (Metric.closedBall x (3*r)) < b ∧
      ∀ᶠ j in atTop, (S j).curvatureEnergyMeasure (Metric.closedBall x (3*r)) < b ∧
        ∃ m : M, (S j).position m ∈ Metric.ball x (r/4) ∧
          Metric.ball ((S j).position m) (2*r) ⊆ Metric.closedBall x (3*r) ∧
          (S j).curvatureEnergyMeasure (Metric.ball ((S j).position m) (2*r)) < b := by
  let (j : ℕ) : IsFiniteMeasureOnCompacts (S j).varifold :=
    (S j).isFiniteMeasureOnCompacts_varifold
  let (j : ℕ) : IsFiniteMeasureOnCompacts (S j).curvatureEnergyMeasure :=
    (S j).isFiniteMeasureOnCompacts_curvatureEnergyMeasure
  let (j : ℕ) : IsFiniteMeasureOnCompacts (surfaceVarifoldMass (S j).varifold) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  let : IsFiniteMeasureOnCompacts (surfaceVarifoldMass W) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  obtain ⟨d,hd,b,hb,hΛ,hSmall'⟩ := exists_closedBall_joint_slack_of_singleton_lt hA x hSmall
  let r := d/3
  have hr : 0 < r := by dsimp [r]; positivity
  have hrad : 3*r = d := by dsimp [r]; linarith
  refine ⟨r,hr,b,hb,hrad ▸ hΛ,?_⟩
  filter_upwards [hSmall',hV.surfaceVarifoldMass.eventually_support_meets_ball hx
    (show 0 < r/4 by positivity)] with j hj hMeet
  obtain ⟨y,hy,hSupport⟩ := hMeet
  rw [(S j).support_surfaceVarifoldMass_eq_range] at hSupport
  obtain ⟨m,rfl⟩ := hSupport
  have hSub : Metric.ball ((S j).position m) (2*r) ⊆ Metric.closedBall x (3*r) := by
    intro z hz
    have hz' := Metric.mem_ball.mp hz
    have hy' := Metric.mem_ball.mp hy
    have hTri := dist_triangle z ((S j).position m) x
    exact Metric.mem_closedBall.mpr (by linarith)
  have hFixed : (S j).curvatureEnergyMeasure (Metric.closedBall x (3*r)) < b := hrad ▸ hj
  exact ⟨hFixed,m,hy,hSub,(measure_mono hSub).trans_lt hFixed⟩

namespace ProperImmersedSurfaceSlice

/-- Cauchy–Schwarz on the actual material preimage of an open ball.
The squared factor is the full second fundamental form energy, and the
area factor counts each sheet. -/
public theorem integral_sqrt_secondFundamentalSq_le_sqrt_area_mul_energy
    (S : ProperImmersedSurfaceSlice M E) (y : E) (r : ℝ) :
    (∫ m in S.position ⁻¹' Metric.ball y r, Real.sqrt (S.secondFundamentalSq m) ∂S.area) ≤
      Real.sqrt (S.area.real (S.position ⁻¹' Metric.ball y r) *
        S.curvatureEnergyMeasure.real (Metric.ball y r)) := by
  let B := S.position ⁻¹' Metric.ball y r
  let ν := S.area.restrict B
  let := S.area_compact_finite
  have hfinite : S.area B < ⊤ :=
    (measure_mono (preimage_mono Metric.ball_subset_closedBall)).trans_lt
      ((S.proper.isCompact_preimage (isCompact_closedBall y r)).measure_lt_top)
  let : IsFiniteMeasure ν := ⟨by simpa [ν,Measure.restrict_apply_univ] using hfinite⟩
  let Z (m : M) := Real.sqrt (S.secondFundamentalSq m)
  have hZ : Continuous Z := Real.continuous_sqrt.comp S.continuous_secondFundamentalSq
  have hNorm (m : M) : ‖Z m‖ = Z m := Real.norm_of_nonneg (Real.sqrt_nonneg _)
  have hSq (m : M) : Z m ^ 2 = S.secondFundamentalSq m :=
    Real.sq_sqrt (S.secondFundamentalSq_nonneg m)
  have hI : Integrable (fun m ↦ ‖Z m‖^2) ν := by
    simp only [hNorm,hSq]
    exact S.integrableOn_secondFundamentalSq_of_subset_isCompact
      (B := Metric.ball y r) Metric.ball_subset_closedBall (isCompact_closedBall y r)
  have h := integral_norm_le_sqrt_mass_sq hZ.aestronglyMeasurable hI
  simp only [hSq,hNorm,ν,measureReal_def,Measure.restrict_apply_univ] at h
  rw [S.curvatureEnergyMeasure_real_ball]
  exact h

end ProperImmersedSurfaceSlice

/-- A quadratic area bound gives the exact local area and an (L^1)
curvature bound on the same recentered material ball. -/
public theorem exists_smallCurvature_material_neighborhood_with_quadratic_area
    (S : ℕ → ProperImmersedSurfaceSlice M E) (W : Measure (SurfaceVarifoldPoint E))
    [IsFiniteMeasureOnCompacts W] (Λ : Measure E) [Λ.OuterRegular]
    (hV : VagueMeasureTendsto (fun j ↦ (S j).varifold) atTop W)
    (hA : VagueMeasureTendsto (fun j ↦ (S j).curvatureEnergyMeasure) atTop Λ)
    {Ω : ℝ} (hΩ₀ : 0 ≤ Ω) (hΩ : ∀ j y r, 0 < r →
      surfaceVarifoldMass (S j).varifold (Metric.ball y r) ≤ ENNReal.ofReal (Ω * r^2))
    {x : E} (hx : x ∈ (surfaceVarifoldMass W).support) {ε : ℝ≥0∞} (hSmall : Λ {x} < ε) :
    ∃ r : ℝ, 0 < r ∧ ∃ b : ℝ≥0∞, b < ε ∧ Λ (Metric.closedBall x (3*r)) < b ∧
      ∀ᶠ j in atTop, (S j).curvatureEnergyMeasure (Metric.closedBall x (3*r)) < b ∧
        ∃ m : M, (S j).position m ∈ Metric.ball x (r/4) ∧
          (let B := Metric.ball ((S j).position m) (2*r)
           B ⊆ Metric.closedBall x (3*r) ∧ (S j).curvatureEnergyMeasure B < b ∧
            (S j).area.real ((S j).position ⁻¹' B) ≤ Ω * (2*r)^2 ∧
            (∫ q in (S j).position ⁻¹' B, Real.sqrt ((S j).secondFundamentalSq q) ∂(S j).area) ≤
              Real.sqrt (Ω * (2*r)^2 * b.toReal)) := by
  obtain ⟨r,hr,b,hb,hΛ,hEv⟩ := exists_smallCurvature_material_neighborhood S W Λ hV hA hx hSmall
  have hbFinite : b ≠ ⊤ := ne_of_lt (hb.trans_le le_top)
  refine ⟨r,hr,b,hb,hΛ,?_⟩
  filter_upwards [hEv] with j hj
  obtain ⟨hFixed,m,hm,hSub,hCurv⟩ := hj
  let y := (S j).position m
  let B := Metric.ball y (2*r)
  have hArea := hΩ j y (2*r) (by positivity)
  rw [(S j).surfaceVarifoldMass_eq,
    Measure.map_apply (S j).proper.continuous.measurable measurableSet_ball] at hArea
  have hAreaReal : (S j).area.real ((S j).position ⁻¹' B) ≤ Ω * (2*r)^2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hArea
    rwa [ENNReal.toReal_ofReal (mul_nonneg hΩ₀ (sq_nonneg _))] at h
  have hCurvReal : (S j).curvatureEnergyMeasure.real B ≤ b.toReal :=
    ENNReal.toReal_mono hbFinite hCurv.le
  refine ⟨hFixed,m,hm,hSub,hCurv,hAreaReal,?_⟩
  exact ((S j).integral_sqrt_secondFundamentalSq_le_sqrt_area_mul_energy y (2*r)).trans
    (Real.sqrt_le_sqrt (mul_le_mul hAreaReal hCurvReal measureReal_nonneg
      (mul_nonneg hΩ₀ (sq_nonneg _))))

end LeanGeometry.Ilmanen1995
