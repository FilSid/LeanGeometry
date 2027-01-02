module

public import LeanGeometry.Ilmanen1995.LabeledComponentDisks
import all LeanGeometry.Ilmanen1995.MaterialComponents
import Mathlib.Tactic.Linarith

/-! # Disjoint full component labels on the approximating cuts -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology ProperImmersedSurfaceSlice
open scoped ENNReal

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M]
    [BorelSpace M] [SecondCountableTopology M] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} {p : E} {r s η : ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {V : Fin m → Measure (SurfaceVarifoldPoint E)}

/-- Distinct components partition each material cut even if their spatial
images meet. The total marked measure is the exact restriction at every
index, and the individual areas converge to the prescribed marginals. -/
public theorem HasEmbeddedComponentSequence.complete_labels
    (h : HasEmbeddedComponentSequence S p (r/4) s η V) :
    ∃ (φ : ℕ → ℕ) (t : ℕ → ℝ) (D : ℕ → Fin m → Set M), StrictMono φ ∧
      Tendsto t atTop (𝓝 s) ∧
      (∀ i, let X := S (φ i)
        t i ∈ Ioo (r/4) (r/2) ∧ X.IsComponentLabeling p (r/4) (t i) m (D i) ∧
        Pairwise (Disjoint on D i) ∧ (⋃ j, D i j) = X.position ⁻¹' closedBall p (t i) ∧
        (∑ j, X.partVarifold (D i j)) =
          X.varifold.restrict (Prod.fst ⁻¹' closedBall p (t i)) ∧
        ∀ j, IsClosedEmbedding ((D i j).domRestrict X.position) ∧
          ∀ z ∈ closedBall p (t i), ∀ b ∈ Ioc (0:ℝ) (t i),
            X.area.real (D i j ∩ X.position ⁻¹' ball z b) < Real.pi*(1+η)*b^2) ∧
      (∀ j, VagueMeasureTendsto (fun n ↦ (S (φ n)).partVarifold (D n j)) atTop (V j)) ∧
      ∀ j, VagueMeasureTendsto (fun n ↦
        (μHE[2] : Measure E).restrict ((S (φ n)).position '' D n j))
        atTop (surfaceVarifoldMass (V j)) := by
  obtain ⟨φ,t,D,hφ,ht,hl,he,hv,hμ⟩ := h.hausdorff_limits
  refine ⟨φ,t,D,hφ,ht,?_,hv,hμ⟩
  intro i X
  obtain ⟨hc,e,hD⟩ := hl i
  refine ⟨⟨hc.1.1,by linarith [hc.1.2]⟩,hl i,?_,?_,(hl i).sum_partVarifold,he i⟩
  · intro j k hjk
    change Disjoint (D i j) (D i k)
    rw [hD,hD]
    exact component_disjoint _ (e.injective.ne hjk)
  · simp only [X,hD,e.surjective.iUnion_comp materialComponent,component_cover]

end LeanGeometry.Ilmanen1995
