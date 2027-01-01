module

public import LeanGeometry.Ilmanen1995.SelectedEmbeddedSheets

/-! # The area of the approximating images, counted by label

On every graph window, summing ordinary Hausdorff integrals of the images
of the individual embedded pieces gives the limit area with multiplicity.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology ProperImmersedSurfaceSlice
open scoped ENNReal

variable {M E X : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m : ℕ} {p : E} {r s δ : ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {W : Measure (SurfaceVarifoldPoint E)} {ν : Measure E} {θ : E → ℝ}
    {Q : Set E} {f : X → E} {A : EmbeddedShrinkerChartAtlas E}

/-- A single sequence of labeled portions works for every local test
and every graph window. Coincident spatial images are counted by label. -/
public theorem HasEmbeddedSheetApproximation.area_sum
    (h : HasEmbeddedSheetApproximation S p s V)
    (hu : HasUniformSheetEstimates S W θ p r s δ V) :
    ∃ (φ : ℕ → ℕ) (D : ℕ → Fin m → Set M), StrictMono φ ∧
      (∀ n j, IsClosed (D n j) ∧ IsOpen (D n j ∩ (S (φ n)).position ⁻¹' ball p s) ∧
        (S (φ n)).IsEmbeddedMaterialPart (D n j) p (s/4000) (Real.pi*(1+1/100))) ∧
      (∀ j, VagueMeasureTendsto (fun n ↦ (S (φ n)).partVarifold (D n j)) atTop (V j)) ∧
      ∀ t ≤ s/4000, HasAtlasGraphDisks W ν Q θ f A p r t δ V →
        ∀ g : E → ℝ, Continuous g → tsupport g ⊆ ball p t →
          Tendsto (fun n ↦ ∑ j, ∫ z in (S (φ n)).position '' (D n j ∩
            (S (φ n)).position ⁻¹' closedBall p (s/4000)), g z ∂μHE[2])
            atTop (𝓝 (∫ z, g z ∂ν)) := by
  obtain ⟨φ,D,hφ,hD,hv,hg⟩ := h
  refine ⟨φ,D,hφ,hD,hv,?_⟩
  intro t ht ha g hc hsub
  have hk : HasCompactSupport g :=
    (isCompact_closedBall p t).of_isClosed_subset (isClosed_tsupport g)
      (hsub.trans ball_subset_closedBall)
  have hz (x) (hx : x ∉ ball p t) : g x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hsub h))
  have hi (j : Fin m) (_ : j ∈ Finset.univ) :
      Integrable g ((surfaceVarifoldMass (V j)).restrict (ball p t)) := by
    let : (V j).Regular := hu.1.2.1.1 j
    let := isFiniteMeasureOnCompacts_surfaceVarifoldMass (V j)
    exact (hc.integrable_of_hasCompactSupport hk).restrict
  have heq : (∫ z, g z ∂ν) = ∑ j, ∫ z, g z ∂surfaceVarifoldMass (V j) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, ha.mass,
      integral_finsetSum_measure hi]
    exact Finset.sum_congr rfl fun _ _ ↦ setIntegral_eq_integral_of_forall_compl_eq_zero hz
  rw [heq]
  exact tendsto_finsetSum _ fun j _ ↦ hg j g hc (hsub.trans (ball_subset_ball ht))

end LeanGeometry.Ilmanen1995
