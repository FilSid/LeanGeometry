module

public import LeanGeometry.Ilmanen1995.PreterminalQuadraticCurvature
public import LeanGeometry.Ilmanen1995.LowDefectCurvatureConcentration
public import LeanGeometry.Ilmanen1995.SmallCurvatureMaterialNeighborhood
import Mathlib.Tactic.Positivity

/-! # Curvature concentration for genuine smooth low-defect slices -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1200000 in
/-- On smooth normalized slices, vanishing local defect and uniform
area growth give common Radon limits of both curvature energies along
a subsequence preserving the position–plane limit. The full curvature
measure has a quadratic budget on closed balls. Below each atom threshold
the small-energy balls work on that same subsequence, with material
centers near every point of the limiting support. -/
public theorem exists_quadratic_concentration_of_smooth_low_defect_slices
    (S : ℕ → ProperImmersedSurfaceSlice M E) (W : Measure (SurfaceVarifoldPoint E))
    [IsFiniteMeasureOnCompacts W]
    (hV : VagueMeasureTendsto (fun j ↦ (S j).varifold) atTop W)
    (hDef : ∀ R : ℝ, 0 < R → Tendsto (fun j ↦ (S j).defectLIntegral 1 R) atTop (𝓝 0))
    (hSmooth : ∀ j, ContMDiff IP 𝓘(ℝ, E) ∞ (S j).position)
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    {C : ℝ} (hC : 0 ≤ C)
    (hArea : ∀ j x r, 0 < r → surfaceVarifoldMass (S j).varifold (Metric.ball x r) ≤
      ENNReal.ofReal (C*r^2)) :
    ∃ (ΛH ΛA : Measure E) (φ : ℕ → ℕ), StrictMono φ ∧ ΛH.Regular ∧ ΛA.Regular ∧
      VagueMeasureTendsto (fun j ↦ (S (φ j)).varifold) atTop W ∧
      (∀ R : ℝ, 0 < R → Tendsto (fun j ↦ (S (φ j)).defectLIntegral 1 R) atTop (𝓝 0)) ∧
      VagueMeasureTendsto (fun j ↦ (S (φ j)).meanCurvatureEnergyMeasure) atTop ΛH ∧
      VagueMeasureTendsto (fun j ↦ (S (φ j)).curvatureEnergyMeasure) atTop ΛA ∧
      (∀ R : ℝ, 0 < R → ∃ L : ℝ≥0, ∀ j, (S j).curvatureEnergyMeasure (Metric.ball 0 R) ≤ L) ∧
      (∀ R : ℝ, 0 < R → ∀ j, (S j).curvatureEnergyMeasure (Metric.ball 0 R) ≤
        ENNReal.ofReal ((4*Real.pi*(G:ℝ)+96*C)+(18*C)*R^2+(S j).defectEnergy 1 (3*R))) ∧
      (∀ R : ℝ, 0 ≤ R → ΛA (Metric.closedBall 0 R) ≤
        ENNReal.ofReal ((4*Real.pi*(G:ℝ)+96*C)+(18*C)*R^2)) ∧
      (∀ R ε : ℝ, 0 ≤ R → 0 < ε →
        (largeAtomSet ΛA (Metric.closedBall 0 R) (ENNReal.ofReal ε)).Finite ∧
        ((largeAtomSet ΛA (Metric.closedBall 0 R) (ENNReal.ofReal ε)).ncard : ℝ)*ε ≤
          (4*Real.pi*(G:ℝ)+96*C)+(18*C)*R^2) ∧
      (∀ (x : E) (ε : ℝ≥0∞), ΛA {x} < ε →
        ∃ r : ℝ, 0 < r ∧ ∃ b : ℝ≥0∞, b < ε ∧ ΛA (Metric.closedBall x r) < b ∧
          ∀ᶠ j in atTop, (S (φ j)).curvatureEnergyMeasure (Metric.closedBall x r) < b) ∧
      ∀ x ∈ (surfaceVarifoldMass W).support, ∀ (ε : ℝ≥0∞), ΛA {x} < ε →
        ∃ r : ℝ, 0 < r ∧ ∃ b : ℝ≥0∞, b < ε ∧ ΛA (Metric.closedBall x (3*r)) < b ∧
          ∀ᶠ j in atTop, (S (φ j)).curvatureEnergyMeasure (Metric.closedBall x (3*r)) < b ∧
            ∃ m : M, (S (φ j)).position m ∈ Metric.ball x (r/4) ∧
              (let B := Metric.ball ((S (φ j)).position m) (2*r)
               B ⊆ Metric.closedBall x (3*r) ∧ (S (φ j)).curvatureEnergyMeasure B < b ∧
               (S (φ j)).area.real ((S (φ j)).position ⁻¹' B) ≤ C*(2*r)^2 ∧
               (∫ q in (S (φ j)).position ⁻¹' B, Real.sqrt ((S (φ j)).secondFundamentalSq q)
                 ∂(S (φ j)).area) ≤ Real.sqrt (C*(2*r)^2*b.toReal)) := by
  have hPoint (R : ℝ) (hR : 0 < R) (j : ℕ) :=
    (S j).curvatureEnergyMeasure_ball_le_unit_defect_add_quadratic
      (hSmooth j) hG hC (hArea j 0) hR
  have hUniform (R : ℝ) (hR : 0 < R) : ∃ L : ℝ≥0, ∀ j,
      (S j).curvatureEnergyMeasure (Metric.ball 0 R) ≤ L := by
    have hDefR := tendsto_defectEnergy_of_lintegral S 1 (3*R) (hDef _ (by positivity))
    obtain ⟨D,hD⟩ := Bornology.IsBounded.exists_norm_le
      (Metric.isBounded_range_of_tendsto _ hDefR)
    refine ⟨((4*Real.pi*(G:ℝ)+96*C)+(18*C)*R^2+D).toNNReal,fun j ↦ ?_⟩
    have hj : |(S j).defectEnergy 1 (3*R)| ≤ D := by
      simpa only [Real.norm_eq_abs] using hD _ (mem_range_self j)
    exact (hPoint R hR j).trans (ENNReal.ofReal_le_ofReal
      (add_le_add_right ((le_abs_self _).trans hj) _))
  obtain ⟨ΛH,ΛA,φ,hφ,hΛH,hΛA,hV',hDef',hHlimit,hAlimit,_⟩ :=
    exists_vague_curvatureEnergy_subseq_of_vague_unit_defect S W hV hDef hUniform
  let : ΛA.Regular := hΛA
  let (j : ℕ) : IsFiniteMeasureOnCompacts (S (φ j)).curvatureEnergyMeasure :=
    (S (φ j)).isFiniteMeasureOnCompacts_curvatureEnergyMeasure
  have hBudget (R : ℝ) (hR : 0 < R) : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, (S (φ j)).curvatureEnergyMeasure (Metric.ball 0 R) ≤
        ENNReal.ofReal ((4*Real.pi*(G:ℝ)+96*C)+(18*C)*R^2+e j) :=
    ⟨fun j ↦ (S (φ j)).defectEnergy 1 (3*R),
      tendsto_defectEnergy_of_lintegral (S ∘ φ) 1 (3*R) (hDef' _ (by positivity)),
      .of_forall fun j ↦ hPoint R hR (φ j)⟩
  refine ⟨ΛH,ΛA,φ,hφ,hΛH,hΛA,hV',hDef',hHlimit,hAlimit,hUniform,hPoint,?_,?_,?_,?_⟩
  · intro R hR
    exact measure_closedBall_le_of_vague_quadratic_budget hAlimit 0
      (4*Real.pi*(G:ℝ)+96*C) (18*C) hBudget hR
  · intro R ε hR hε
    exact finite_largeAtomSet_closedBall_ncard_mul_le_of_vague_quadratic_budget
      hAlimit 0 (by positivity) (by positivity) hBudget hR hε
  · intro x ε hε
    exact exists_closedBall_joint_slack_of_singleton_lt hAlimit x hε
  · intro x hx ε hε
    exact exists_smallCurvature_material_neighborhood_with_quadratic_area (S ∘ φ) W ΛA
      hV' hAlimit hC (fun j ↦ hArea (φ j)) hx hε

/-- Even without a prescribed position–plane limit, quadratic area growth
gives compactness on the joint space. Extract a weak static shrinker and
both curvature measures on one subsequence of the original smooth slices.
The conclusion does not assert integer rectifiability of the limit. -/
public theorem exists_weakShrinker_quadratic_concentration_of_smooth_low_defect_slices
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (hDef : ∀ R : ℝ, 0 < R → Tendsto (fun j ↦ (S j).defectLIntegral 1 R) atTop (𝓝 0))
    (hSmooth : ∀ j, ContMDiff IP 𝓘(ℝ, E) ∞ (S j).position)
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    {C : ℝ} (hC : 0 ≤ C)
    (hArea : ∀ j x r, 0 < r → surfaceVarifoldMass (S j).varifold (Metric.ball x r) ≤
      ENNReal.ofReal (C*r^2)) :
    ∃ (W : Measure (SurfaceVarifoldPoint E)) (ΛH ΛA : Measure E) (φ : ℕ → ℕ),
      StrictMono φ ∧ W.Regular ∧ IsWeakStaticSurfaceShrinker W ∧ ΛH.Regular ∧ ΛA.Regular ∧
      VagueMeasureTendsto (fun j ↦ (S (φ j)).varifold) atTop W ∧
      (∀ R : ℝ, 0 < R → Tendsto (fun j ↦ (S (φ j)).defectLIntegral 1 R) atTop (𝓝 0)) ∧
      VagueMeasureTendsto (fun j ↦ (S (φ j)).meanCurvatureEnergyMeasure) atTop ΛH ∧
      VagueMeasureTendsto (fun j ↦ (S (φ j)).curvatureEnergyMeasure) atTop ΛA ∧
      (∀ R : ℝ, 0 ≤ R → ΛA (Metric.closedBall 0 R) ≤
        ENNReal.ofReal ((4*Real.pi*(G:ℝ)+96*C)+(18*C)*R^2)) ∧
      (∀ R ε : ℝ, 0 ≤ R → 0 < ε →
        (largeAtomSet ΛA (Metric.closedBall 0 R) (ENNReal.ofReal ε)).Finite ∧
        ((largeAtomSet ΛA (Metric.closedBall 0 R) (ENNReal.ofReal ε)).ncard : ℝ)*ε ≤
          (4*Real.pi*(G:ℝ)+96*C)+(18*C)*R^2) ∧
      ∀ x ∈ (surfaceVarifoldMass W).support, ∀ (ε : ℝ≥0∞), ΛA {x} < ε →
        ∃ r : ℝ, 0 < r ∧ ∃ b : ℝ≥0∞, b < ε ∧ ΛA (Metric.closedBall x (3*r)) < b ∧
          ∀ᶠ j in atTop, (S (φ j)).curvatureEnergyMeasure (Metric.closedBall x (3*r)) < b ∧
            ∃ m : M, (S (φ j)).position m ∈ Metric.ball x (r/4) ∧
              (let B := Metric.ball ((S (φ j)).position m) (2*r)
               B ⊆ Metric.closedBall x (3*r) ∧ (S (φ j)).curvatureEnergyMeasure B < b ∧
               (S (φ j)).area.real ((S (φ j)).position ⁻¹' B) ≤ C*(2*r)^2 ∧
               (∫ q in (S (φ j)).position ⁻¹' B, Real.sqrt ((S (φ j)).secondFundamentalSq q)
                 ∂(S (φ j)).area) ≤ Real.sqrt (C*(2*r)^2*b.toReal)) := by
  have hComp (K : Set (SurfaceVarifoldPoint E)) (hK : IsCompact K) :
      ∃ D : ℝ≥0, ∀ j, (S j).varifold K ≤ D := by
    obtain ⟨R,hR,hSub⟩ := (hK.image continuous_fst).isBounded.subset_ball_lt 0 (0 : E)
    refine ⟨(C*R^2).toNNReal,fun j ↦ ?_⟩
    refine le_trans ?_ (hArea j 0 R hR)
    rw [surfaceVarifoldMass, Measure.map_apply measurable_fst measurableSet_ball]
    exact measure_mono (fun _ hx ↦ hSub (mem_image_of_mem _ hx))
  obtain ⟨W,ψ,hψ,hW,hV⟩ := exists_vague_subseq_of_uniform_compact_mass
    (fun j ↦ (S j).varifold) hComp
  let : W.Regular := hW
  have hDef' (R : ℝ) (hR : 0 < R) := (hDef R hR).comp hψ.tendsto_atTop
  have hStatic := isWeakStaticSurfaceShrinker_of_vague_materialDefect
    (S ∘ ψ) (fun _ ↦ 1) hV tendsto_const_nhds hDef'
  obtain ⟨ΛH,ΛA,φ,hφ,hΛH,hΛA,hV',hDef'',hH,hA,_,_,hBudget,hCount,_,hSmall⟩ :=
    exists_quadratic_concentration_of_smooth_low_defect_slices (S ∘ ψ) W hV hDef'
      (fun j ↦ hSmooth (ψ j)) hG hC (fun j ↦ hArea (ψ j))
  exact ⟨W,ΛH,ΛA,ψ ∘ φ,hψ.comp hφ,hW,hStatic,hΛH,hΛA,hV',hDef'',hH,hA,hBudget,hCount,hSmall⟩

end LeanGeometry.Ilmanen1995
