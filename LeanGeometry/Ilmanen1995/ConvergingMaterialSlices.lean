module

public import LeanGeometry.Ilmanen1995.WeakBlowupConcentration
public import LeanGeometry.Ilmanen1995.UndoTimeNormalization
public import LeanGeometry.Ilmanen1995.RecoverMaterialDefect
public import LeanGeometry.Ilmanen1995.ClosedDiscreteConcentration
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.Positivity

/-! # Physical slices of a blowup and the concentration set -/

namespace LeanGeometry.Ilmanen1995

open Filter Huisken1990 MeasureTheory Set
open scoped ContDiff ENNReal Manifold MeasureTheory Topology

local notation "Plane" => ℝ × ℝ
local notation "mod" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold mod ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- The original material maps and area at the selected times. There is
no additional dilation to unit time in these three vague limits or in
the convergence of the images. The defect is local in space. -/
@[expose] public def HasConvergingMaterialSlices
    (F : ℝ × M → E) (μ : ℝ → Measure M) (y : E) (T : ℝ) (k t : ℕ → ℝ)
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (W : Measure (SurfaceVarifoldPoint E)) (ν Λ : Measure E) (C : ℝ) : Prop :=
  (∀ j, 0 < k j) ∧ Tendsto k atTop (𝓝 0) ∧ Tendsto t atTop (𝓝 (-1)) ∧
  (∀ j, t j < 0 ∧ T + k j^2 * t j ∈ Ioo 0 T ∧
    (S j).position = (fun x ↦ parabolicMaterialPosition y T (k j) F (t j,x)) ∧
    (S j).area = parabolicMaterialMeasure T (k j) μ (t j) ∧
    ContMDiff mod 𝓘(ℝ, E) ∞ (S j).position ∧
    (∀ i, ContDiffOn ℝ 3 ((S j).position ∘ (S j).inverse i) ((S j).charts i).target) ∧
    ∀ x : E, ∀ r > 0, surfaceVarifoldMass (S j).varifold (Metric.ball x r) ≤
      ENNReal.ofReal (C*r^2)) ∧
  VagueMeasureTendsto (fun j ↦ (S j).varifold) atTop W ∧
  VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (k j)
    (fun s ↦ (μ s).map (fun x ↦ F (s,x))) (t j)) atTop ν ∧
  VagueMeasureTendsto (fun j ↦ (S j).curvatureEnergyMeasure) atTop Λ ∧
  TendstoLocallyHausdorff (fun j ↦ range (S j).position) ν.support ∧
  (∀ R : ℝ, 0 < R →
    Tendsto (fun j ↦ (S j).defectLIntegral (-t j) R) atTop (𝓝 0))

/-- Recover the physical slices from normalized approximants while
preserving the joint, area, curvature and local support limits. -/
public theorem exists_convergingMaterialSlices_of_normalized
    {F : ℝ × M → E} (hFM : Measurable F) {μ : ℝ → Measure M}
    {y : E} {T C : ℝ}
    (hSmooth : ∀ s ∈ Ico 0 T, ContMDiff mod 𝓘(ℝ, E) ∞ (fun x ↦ F (s,x)))
    (hGrowth : ∀ s ∈ Ico 0 T, ∀ x : E, ∀ r > 0,
      ((μ s).map (fun z ↦ F (s,z))) (Metric.ball x r) ≤ ENNReal.ofReal (C*r^2))
    {k t : ℕ → ℝ} (hp : ∀ j, 0 < k j) (hk : Tendsto k atTop (𝓝 0))
    (ht : Tendsto t atTop (𝓝 (-1)))
    (U : ℕ → ProperImmersedSurfaceSlice M E)
    (hPhys : ∀ j, t j < 0 ∧ T + k j^2 * t j ∈ Ioo 0 T ∧
      (U j).position = (fun x ↦ (Real.sqrt (-t j))⁻¹ •
          (parabolicMaterialPosition y T (k j) F (t j,x))) ∧
      (U j).area = ENNReal.ofReal ((Real.sqrt (-t j))⁻¹ ^ 2) •
          parabolicMaterialMeasure T (k j) μ (t j))
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W] {ν Λ : Measure E}
    (hMass : surfaceVarifoldMass W = ν)
    (hV : VagueMeasureTendsto (fun i ↦ (U i).varifold) atTop W)
    (hΛ : VagueMeasureTendsto (fun i ↦ (U i).curvatureEnergyMeasure) atTop Λ)
    (hDef : ∀ R : ℝ, 0 < R →
      Tendsto (fun i ↦ (U i).defectLIntegral 1 R) atTop (𝓝 0)) :
    ∃ S, HasConvergingMaterialSlices F μ y T k t S W ν Λ C := by
  let a (j : ℕ) := Real.sqrt (-t j)
  have hneg (j : ℕ) : 0 < -t j := neg_pos.mpr (hPhys j).1
  have ha (j : ℕ) : 0 < a j := Real.sqrt_pos.mpr (hneg j)
  have hτ : Tendsto (fun j ↦ -t j) atTop (𝓝 1) := by simpa using ht.neg
  have hlim : Tendsto a atTop (𝓝 1) := by simpa [a] using hτ.sqrt
  let S (j : ℕ) := (U j).parabolicZoom 0 (inv_pos.mpr (ha j))
  have hx (j : ℕ) :
      (S j).position = (fun x ↦ parabolicMaterialPosition y T (k j) F (t j,x)) := by
    funext x
    change ((a j)⁻¹)⁻¹ • ((U j).position x - 0) = _
    rw [inv_inv,sub_zero,(hPhys j).2.2.1]
    exact smul_inv_smul₀ (ha j).ne' _
  have hm (j : ℕ) : (S j).area = parabolicMaterialMeasure T (k j) μ (t j) := by
    change ENNReal.ofReal (((a j)⁻¹)⁻¹ ^ 2) • (U j).area = _
    rw [inv_inv,(hPhys j).2.2.2,smul_smul,← ENNReal.ofReal_mul (sq_nonneg _)]
    change ENNReal.ofReal ((a j)^2 * (a j)⁻¹^2) • _ = _
    rw [← mul_pow,mul_inv_cancel₀ (ha j).ne',one_pow,ENNReal.ofReal_one,one_smul]
  have he (j : ℕ) : surfaceVarifoldMass (S j).varifold =
      parabolicAreaFlowRescale y T (k j) (fun s ↦ (μ s).map (fun x ↦ F (s,x))) (t j) := by
    rw [(S j).surfaceVarifoldMass_eq,hx,hm]
    exact map_parabolicMaterialPosition y T (k j) (t j) F hFM μ
  obtain ⟨hv,hl,hh⟩ := limits_of_vague_unit_defect_near_one U hV hΛ hDef hlim ha
  change VagueMeasureTendsto (fun j ↦ (S j).varifold) atTop W at hv
  rw [hMass] at hh
  refine ⟨S,hp,hk,ht,?_,hv,?_,hl,hh,tendsto_defectLIntegral_of_unit_zooms U hneg hτ hDef⟩
  · intro j
    obtain ⟨h1,h2,_⟩ := hPhys j
    have htime : T + k j^2 * t j ∈ Ico 0 T := ⟨h2.1.le,h2.2⟩
    have hS : ContMDiff mod 𝓘(ℝ, E) ∞ (S j).position := by
      rw [hx]
      have hg : ContDiff ℝ ∞ (fun z : E ↦ (k j)⁻¹ • (z-y)) :=
        (contDiff_id.sub contDiff_const).const_smul _
      exact hg.contMDiff.comp (hSmooth _ htime)
    refine ⟨h1,h2,hx j,hm j,hS,?_,?_⟩
    · intro i
      have h := (hS.comp_contMDiffOn ((S j).chartSmooth i)).contDiffOn
      exact (h.of_le (by simp : (3 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).congr
        (fun _ hz ↦ congrArg (S j).position ((S j).inverse_eq i hz))
    · intro x r hr
      rw [he]
      exact parabolicAreaRescale_ball_le_of_quadratic_bound y x (hp j) (hGrowth _ htime) hr
  · simp_rw [← he,← hMass]
    exact hv.surfaceVarifoldMass

omit [IsManifold mod ∞ M] in
/-- The projection covers and the common closed-ball estimates apply to
the original selected surfaces off the very same concentration set. -/
public theorem HasConvergingMaterialSlices.exists_concentration_and_covers
    [Nonempty M] {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T : ℝ} {k t : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    [IsFiniteMeasureOnCompacts W] {ν Λ : Measure E} [Λ.Regular] {C : ℝ}
    (hs : HasConvergingMaterialSlices F μ y T k t S W ν Λ C)
    (hm : surfaceVarifoldMass W = ν) (hc : 0 ≤ C) (B : ℝ → ℝ)
    (hb : ∀ R e : ℝ, 0 ≤ R → 0 < e →
      (largeAtomSet Λ (Metric.closedBall 0 R) (ENNReal.ofReal e)).Finite ∧
      ((largeAtomSet Λ (Metric.closedBall 0 R) (ENNReal.ofReal e)).ncard : ℝ)*e ≤ B R)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Q, HasCurvatureConcentrationSet S Λ ν.support Q ε B ∧
      ∀ x ∈ ν.support \ Q, ∀ δ a b : ℝ, 0 < δ → 0 < a → a < b →
        2 * Real.sqrt (b^2+2*δ*b) < 1 →
          HasSelectedGaussProjectionCovers S Λ C x (ENNReal.ofReal (ε^2)) δ a b := by
  obtain ⟨_,_,_,hphys,hv,_,hl,hh,_⟩ := hs
  obtain ⟨Q,hq⟩ := exists_curvatureConcentrationSet_of_localHausdorff
    S hl Measure.isClosed_support hh B hb hε
  refine ⟨Q,hq,?_⟩
  intro x hx δ a b hd ha hab htilt
  have he : Λ {x} < ENNReal.ofReal (ε^2) := lt_of_not_ge (by
    rw [hq.1] at hx
    exact hx.2)
  exact exists_gauss_patch_projection_covers_on_selected_smallCurvature_slices S
    (fun j ↦ (hphys j).2.2.2.2.2.1) W Λ hv hl hc (fun j ↦ (hphys j).2.2.2.2.2.2)
    (hm.symm ▸ hx.1) he hd ha hab htilt

end LeanGeometry.Ilmanen1995
