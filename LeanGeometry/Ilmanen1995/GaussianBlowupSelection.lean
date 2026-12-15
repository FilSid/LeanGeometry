module

public import LeanGeometry.Ilmanen1995.ConvergingMaterialSlices
public import LeanGeometry.Ilmanen1995.GaussianDefectZoom
import LeanGeometry.Ilmanen1995.UniformClosedBallBudget
import Mathlib.Tactic.Positivity

/-! # One sequence for the Gaussian defect, curvature budget and concentration -/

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

/-- Joint selection on pp. 21–22. The single scale index fixes the time,
the whole-space error in (21), and the curvature error simultaneously
on all closed balls up to a radius tending to infinity. Neither these
indices nor the limiting measures depend on the concentration threshold.
The projection covers are on approximants, with their seam sets. -/
@[expose] public def HasGaussianBlowupSelection
    (F : ℝ × M → E) (μ : ℝ → Measure M) (y : E) (T : ℝ) (k t : ℕ → ℝ)
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (W : Measure (SurfaceVarifoldPoint E)) (ν Λ : Measure E) (C : ℝ) (B : ℝ → ℝ) : Prop :=
  HasConvergingMaterialSlices F μ y T k t S W ν Λ C ∧
    Tendsto (fun j ↦ (S j).gaussianDefectLIntegral 0 0 (t j)) atTop (𝓝 0) ∧
    (∀ j : ℕ, let e := 1 / ((j : ℝ)+1)
      t j ∈ Ioc (-1-e) (-1) ∧ (S j).gaussianDefectLIntegral 0 0 (t j) < ENNReal.ofReal e ∧
        ∀ R ∈ Icc 0 ((j : ℝ)+1),
          (S j).curvatureEnergyMeasure (Metric.closedBall 0 R) < ENNReal.ofReal (B R+e)) ∧
    (∀ R : ℝ, 0 ≤ R → Λ (Metric.closedBall 0 R) ≤ ENNReal.ofReal (B R)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ Q, HasCurvatureConcentrationSet S Λ ν.support Q ε B ∧
      ∀ x ∈ ν.support \ Q, ∀ δ a b : ℝ, 0 < δ → 0 < a → a < b →
        2 * Real.sqrt (b^2+2*δ*b) < 1 →
          HasSelectedGaussProjectionCovers S Λ C x (ENNReal.ofReal (ε^2)) δ a b

omit [IsManifold IP ∞ M] in
/-- A single diagonal selection gives uniform curvature bounds with
vanishing slack and weighted defects on the same original slices. -/
public theorem HasConvergingMaterialSlices.exists_gaussianBlowupSelection
    [Nonempty M] {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T : ℝ} {k t : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    [IsFiniteMeasureOnCompacts W] {ν Λ : Measure E} [Λ.Regular] {C : ℝ}
    (h : HasConvergingMaterialSlices F μ y T k t S W ν Λ C)
    (hleft : ∀ j, t j ≤ -1)
    (hg : Tendsto (fun j ↦ (S j).gaussianDefectLIntegral 0 0 (t j)) atTop (𝓝 0))
    (hm : surfaceVarifoldMass W = ν) (hc : 0 ≤ C) (B : ℝ → ℝ) (hB : Continuous B)
    (hp : ∀ R : ℝ, 0 ≤ R → 0 ≤ B R)
    (hb : ∀ R : ℝ, 0 ≤ R → Λ (Metric.closedBall 0 R) ≤ ENNReal.ofReal (B R))
    (hCount : ∀ R e : ℝ, 0 ≤ R → 0 < e →
      (largeAtomSet Λ (Metric.closedBall 0 R) (ENNReal.ofReal e)).Finite ∧
      ((largeAtomSet Λ (Metric.closedBall 0 R) (ENNReal.ofReal e)).ncard : ℝ)*e ≤ B R) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      HasGaussianBlowupSelection F μ y T (k ∘ σ) (t ∘ σ) (S ∘ σ) W ν Λ C B := by
  obtain ⟨hk,hz,ht,hPhys,hV,hA,hΛ,hH,hD⟩ := h
  let (i : ℕ) : IsFiniteMeasureOnCompacts (S i).curvatureEnergyMeasure :=
    (S i).isFiniteMeasureOnCompacts_curvatureEnergyMeasure
  let e (j : ℕ) := 1 / ((j : ℝ)+1)
  have H (j : ℕ) : ∀ᶠ i in atTop,
      t i ∈ Ioc (-1-e j) (-1) ∧ (S i).gaussianDefectLIntegral 0 0 (t i) < ENNReal.ofReal (e j) ∧
        ∀ R ∈ Icc 0 ((j : ℝ)+1),
          (S i).curvatureEnergyMeasure (Metric.closedBall 0 R) < ENNReal.ofReal (B R+e j) := by
    have he : 0 < e j := by dsimp [e]; positivity
    filter_upwards [ht.eventually (lt_mem_nhds (sub_lt_self _ he)),
      hg.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he)),
      hΛ.eventually_closedBall_budget 0 hB hp hb ((j : ℝ)+1) he] with i hi hi' hi''
    exact ⟨⟨hi,hleft i⟩,hi',hi''⟩
  obtain ⟨σ,hσ,hw⟩ := extraction_forall_of_eventually H
  have hs := hσ.tendsto_atTop
  have hS : HasConvergingMaterialSlices F μ y T (k ∘ σ) (t ∘ σ) (S ∘ σ) W ν Λ C :=
    ⟨fun i ↦ hk (σ i),hz.comp hs,ht.comp hs,fun i ↦ hPhys (σ i),hV.comp hs,hA.comp hs,hΛ.comp hs,
      fun K hK ε hε ↦ hs.eventually (hH K hK ε hε),fun R hR ↦ (hD R hR).comp hs⟩
  exact ⟨σ,hσ,hS,hg.comp hs,hw,hb,hS.exists_concentration_and_covers hm hc B hCount⟩

end LeanGeometry.Ilmanen1995
