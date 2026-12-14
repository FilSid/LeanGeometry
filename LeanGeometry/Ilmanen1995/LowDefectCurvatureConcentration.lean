module

public import LeanGeometry.Ilmanen1995.CurvatureAtomConcentration
public import LeanGeometry.Ilmanen1995.LocalDefectCurvatureBounds
public import LeanGeometry.Ilmanen1995.MaterialCurvatureRadonMeasure

/-! # Curvature concentration along the normalized low-defect slices -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- Along a subsequence of the actual normalized low-defect material
slices, the spatial measures of the squared mean curvature converge
vaguely to a regular measure. The same subsequence retains the original
position–plane limit and the vanishing local defects. The mass budget
of the limiting curvature measure bounds the number of large atoms. -/
public theorem exists_vague_meanCurvatureEnergy_subseq_of_vague_unit_defect
    (S : ℕ → ProperImmersedSurfaceSlice M E) (W : Measure (SurfaceVarifoldPoint E))
    (hV : VagueMeasureTendsto (fun j ↦ (S j).varifold) atTop W)
    (hDef : ∀ R : ℝ, 0 < R → Tendsto (fun j ↦ (S j).defectLIntegral 1 R) atTop (𝓝 0)) :
    ∃ (Λ : Measure E) (φ : ℕ → ℕ), StrictMono φ ∧ Λ.Regular ∧
      VagueMeasureTendsto (fun j ↦ (S (φ j)).varifold) atTop W ∧
      (∀ R : ℝ, 0 < R → Tendsto (fun j ↦ (S (φ j)).defectLIntegral 1 R) atTop (𝓝 0)) ∧
      VagueMeasureTendsto (fun j ↦ (S (φ j)).meanCurvatureEnergyMeasure) atTop Λ ∧
      (∀ R : ℝ, 0 < R → ∃ D : ℝ≥0, (∀ j,
        (S j).meanCurvatureEnergyMeasure (Metric.ball 0 R) ≤ D) ∧ Λ (Metric.ball 0 R) ≤ D) ∧
      ∀ (K : Set E), IsCompact K → ∀ ε : ℝ≥0∞, 0 < ε →
        (largeAtomSet Λ K ε).Finite ∧ ((largeAtomSet Λ K ε).ncard : ℝ≥0∞) * ε ≤ Λ K := by
  let μ (j : ℕ) := (S j).meanCurvatureEnergyMeasure
  have hBall (R : ℝ) (hR : 0 < R) : ∃ D : ℝ≥0, ∀ j, μ j (Metric.ball 0 R) ≤ D := by
    obtain ⟨_,D,hD,hBound⟩ := exists_uniform_local_mass_curvature_of_vague_unit_defect S W hV hDef R hR
    refine ⟨D.toNNReal,fun j ↦ ?_⟩
    rw [show μ j (Metric.ball 0 R) = ENNReal.ofReal ((S j).meanCurvatureEnergy R) from
      (S j).meanCurvatureEnergyMeasure_ball_origin R]
    exact ENNReal.ofReal_le_ofReal (hBound j).2
  have hComp (K : Set E) (hK : IsCompact K) : ∃ D : ℝ≥0, ∀ j, μ j K ≤ D := by
    obtain ⟨R,hR,hKR⟩ := hK.isBounded.subset_ball_lt 0 (0 : E)
    obtain ⟨D,hD⟩ := hBall R hR
    exact ⟨D,fun j ↦ (measure_mono hKR).trans (hD j)⟩
  obtain ⟨Λ,φ,hφ,hReg,hConv,hAtoms,hLimit⟩ := exists_vague_subseq_with_largeAtom_bounds μ hComp
  refine ⟨Λ,φ,hφ,hReg,hV.comp hφ.tendsto_atTop,
    fun R hR ↦ (hDef R hR).comp hφ.tendsto_atTop,hConv,?_,hAtoms⟩
  intro R hR
  obtain ⟨D,hD⟩ := hBall R hR
  exact ⟨D,hD,hLimit (Metric.ball 0 R) Metric.isOpen_ball D (.of_forall hD)⟩

/-- A separate local bound on the full second fundamental form energy
gives a companion vague limit on the same subsequence as the squared
mean curvature. Both actual energy measures obey the atom-count bound. -/
public theorem exists_vague_curvatureEnergy_subseq_of_vague_unit_defect
    (S : ℕ → ProperImmersedSurfaceSlice M E) (W : Measure (SurfaceVarifoldPoint E))
    (hV : VagueMeasureTendsto (fun j ↦ (S j).varifold) atTop W)
    (hDef : ∀ R : ℝ, 0 < R → Tendsto (fun j ↦ (S j).defectLIntegral 1 R) atTop (𝓝 0))
    (hA : ∀ R : ℝ, 0 < R → ∃ D : ℝ≥0, ∀ j,
      (S j).curvatureEnergyMeasure (Metric.ball 0 R) ≤ D) :
    ∃ (ΛH ΛA : Measure E) (φ : ℕ → ℕ), StrictMono φ ∧ ΛH.Regular ∧ ΛA.Regular ∧
      VagueMeasureTendsto (fun j ↦ (S (φ j)).varifold) atTop W ∧
      (∀ R : ℝ, 0 < R → Tendsto (fun j ↦ (S (φ j)).defectLIntegral 1 R) atTop (𝓝 0)) ∧
      VagueMeasureTendsto (fun j ↦ (S (φ j)).meanCurvatureEnergyMeasure) atTop ΛH ∧
      VagueMeasureTendsto (fun j ↦ (S (φ j)).curvatureEnergyMeasure) atTop ΛA ∧
      ∀ (K : Set E), IsCompact K → ∀ ε : ℝ≥0∞, 0 < ε →
        ((largeAtomSet ΛH K ε).Finite ∧ ((largeAtomSet ΛH K ε).ncard : ℝ≥0∞) * ε ≤ ΛH K) ∧
        ((largeAtomSet ΛA K ε).Finite ∧ ((largeAtomSet ΛA K ε).ncard : ℝ≥0∞) * ε ≤ ΛA K) := by
  obtain ⟨ΛH,φ,hφ,hRegH,hVar,hDef',hMean,_,hAtomsH⟩ :=
    exists_vague_meanCurvatureEnergy_subseq_of_vague_unit_defect S W hV hDef
  let A (j : ℕ) := (S (φ j)).curvatureEnergyMeasure
  have hComp (K : Set E) (hK : IsCompact K) : ∃ D : ℝ≥0, ∀ j, A j K ≤ D := by
    obtain ⟨R,hR,hKR⟩ := hK.isBounded.subset_ball_lt 0 (0 : E)
    obtain ⟨D,hD⟩ := hA R hR
    exact ⟨D,fun j ↦ (measure_mono hKR).trans (hD (φ j))⟩
  obtain ⟨ΛA,ψ,hψ,hRegA,hFull,hAtomsA,_⟩ := exists_vague_subseq_with_largeAtom_bounds A hComp
  exact ⟨ΛH,ΛA,φ ∘ ψ,hφ.comp hψ,hRegH,hRegA,hVar.comp hψ.tendsto_atTop,
    fun R hR ↦ (hDef' R hR).comp hψ.tendsto_atTop,hMean.comp hψ.tendsto_atTop,hFull,
    fun K hK ε hε ↦ ⟨hAtomsH K hK ε hε,hAtomsA K hK ε hε⟩⟩

end LeanGeometry.Ilmanen1995
