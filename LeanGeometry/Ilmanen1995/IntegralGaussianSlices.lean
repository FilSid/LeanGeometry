module

public import LeanGeometry.Ilmanen1995.GaussianDefectZoom
public import LeanGeometry.Ilmanen1995.IntegralWeakAreaBlowup
import LeanGeometry.Ilmanen1995.ParabolicAreaGrowth
import LeanGeometry.Ilmanen1995.NormalizedLowDefectSlices
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.Positivity

/-! # Integral limits on the actual slices of the weighted selection -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Huisken1990
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "frame" => (![(1,0), (0,1)] : Fin 2 → Plane)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M]
    [IsManifold IP ∞ M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E] in
private theorem undo_zoom (S : ProperImmersedSurfaceSlice M E) {a : ℝ} (ha : 0 < a) :
    (S.parabolicZoom 0 ha).parabolicZoom 0 (inv_pos.mpr ha) = S := by
  simpa only [inv_inv] using S.parabolicZoom_inv_zero (inv_pos.mpr ha)

set_option maxHeartbeats 1200000 in
/-- Smooth material slices satisfying the all-space Gaussian selection
at times approaching −1. One subsequence yields the weak shrinker,
integral tangents and curvature budget, with all three limits in
the original coordinates. -/
public theorem exists_integral_limit_of_gaussian_slices
    (S : ℕ → ProperImmersedSurfaceSlice M E) {t : ℕ → ℝ} (ht : ∀ j, t j < 0)
    (hl : Tendsto t atTop (𝓝 (-1)))
    (hD : Tendsto (fun j ↦ (S j).gaussianDefectLIntegral 0 0 (t j)) atTop (𝓝 0))
    (hSmooth : ∀ j, ContMDiff IP 𝓘(ℝ, E) ∞ (S j).position)
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    {C : ℝ} (hC : 0 ≤ C)
    (hArea : ∀ j x r, 0 < r → ((S j).area.map (S j).position) (Metric.ball x r) ≤
      ENNReal.ofReal (C*r^2))
    {ν : Measure E} [ν.Regular]
    (hν : VagueMeasureTendsto (fun j ↦ normalizedNegativeArea
      (fun _ ↦ (S j).area.map (S j).position) (t j)) atTop ν) :
    let B (R : ℝ) := (4*Real.pi*(G:ℝ)+96*C)+(18*C)*R^2
    ∃ (W : Measure (SurfaceVarifoldPoint E)) (A : Set E) (θ : E → ℝ)
        (τ : A → SurfacePlane E) (Λ : Measure E) (σ : ℕ → ℕ),
      W.Regular ∧ IsWeakStaticSurfaceShrinker W ∧ surfaceVarifoldMass W = ν ∧
      HasSurfaceTangentGraph W A θ τ ∧ IsIntegralSurfaceVarifold W ∧ HasIntegralPlaneTangents W θ ∧
      Λ.Regular ∧ StrictMono σ ∧ VagueMeasureTendsto (fun j ↦ (S (σ j)).varifold) atTop W ∧
      VagueMeasureTendsto (fun j ↦ (S (σ j)).curvatureEnergyMeasure) atTop Λ ∧
      TendstoLocallyHausdorff (fun j ↦ range (S (σ j)).position) ν.support ∧
      (∀ R : ℝ, 0 ≤ R → Λ (Metric.closedBall 0 R) ≤ ENNReal.ofReal (B R)) ∧
      ∀ R e : ℝ, 0 ≤ R → 0 < e →
        (largeAtomSet Λ (Metric.closedBall 0 R) (ENNReal.ofReal e)).Finite ∧
        ((largeAtomSet Λ (Metric.closedBall 0 R) (ENNReal.ofReal e)).ncard : ℝ)*e ≤ B R := by
  intro B
  have hn (j : ℕ) := neg_pos.mpr (ht j)
  have hτ : Tendsto (fun j ↦ -t j) atTop (𝓝 1) := by simpa using hl.neg
  have hL (R : ℝ) (_ : 0 < R) := tendsto_defectLIntegral_of_gaussian S
    (by norm_num : (-1:ℝ) < 0) hl hD R
  obtain ⟨W,φ,hφ,hW,hV,hm,hw⟩ :=
    exists_radon_weakStaticSurfaceShrinker_of_normalized_low_defect_slices S
      (fun j ↦ -t j) hn ν inferInstance (by simpa only [neg_neg] using hν) hτ hL
  let a (j : ℕ) := Real.sqrt (-t j)
  have ha (j : ℕ) : 0 < a j := Real.sqrt_pos.mpr (hn j)
  have hal : Tendsto a atTop (𝓝 1) := by simpa [a] using hτ.sqrt
  let U (j : ℕ) := (S j).parabolicZoom 0 (ha j)
  have hU (j : ℕ) : ContMDiff IP 𝓘(ℝ, E) ∞ (U j).position := by
    have hd : ContDiff ℝ ∞ (fun z : E ↦ (a j)⁻¹ • (z-0)) :=
      (contDiff_id.sub contDiff_const).const_smul _
    exact hd.contMDiff.comp (hSmooth j)
  have hDef (R : ℝ) (hR : 0 < R) :=
    tendsto_normalized_defectLIntegral S (fun j ↦ -t j) hn hτ hL R hR
  let : W.Regular := hW
  obtain ⟨_,Λ,ψ,hψ,_,hΛ,hv,hd,_,hΛv,_,_,hB,hCount,_⟩ :=
    exists_quadratic_concentration_of_smooth_low_defect_slices (U ∘ φ) W hV
      (fun R hR ↦ (hDef R hR).comp hφ.tendsto_atTop) (fun j ↦ hU (φ j)) hG hC
      (fun j x r _ ↦ (S (φ j)).surfaceVarifoldMass_parabolicZoom_ball_le_of_quadratic_bound
        0 (ha (φ j)) (hArea (φ j)) x r)
  let σ := φ ∘ ψ
  have hσ : StrictMono σ := hφ.comp hψ
  have h3 (j i : ℕ) : ContDiffOn ℝ 3 ((U (σ j)).position ∘ (U (σ j)).inverse i)
      ((U (σ j)).charts i).target := by
    have h := ((hU (σ j)).comp_contMDiffOn ((U (σ j)).chartSmooth i)).contDiffOn
    exact (h.of_le (by simp : (3 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).congr
      (fun _ hz ↦ congrArg (U (σ j)).position ((U (σ j)).inverse_eq i hz))
  let : Λ.Regular := hΛ
  obtain ⟨A,θ,τ,hg,hInt,hTan⟩ :=
    exists_integral_tangent_graph_of_vague_unit_defect (U ∘ σ) h3 hv hΛv hd hw
  have h := limits_of_vague_unit_defect_near_one (U ∘ σ) hv hΛv hd
    (hal.comp hσ.tendsto_atTop) (fun j ↦ ha (σ j))
  simp only [Function.comp_apply,U,undo_zoom,hm] at h
  exact ⟨W,A,θ,τ,Λ,σ,hW,hw,hm,hg,hInt,hTan,hΛ,hσ,h.1,h.2.1,h.2.2,hB,hCount⟩

end LeanGeometry.Ilmanen1995
