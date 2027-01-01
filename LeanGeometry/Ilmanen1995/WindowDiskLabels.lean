module

public import LeanGeometry.Ilmanen1995.WindowOpenDisk
public import LeanGeometry.Ilmanen1995.ComponentLabelPartition
import all LeanGeometry.Ilmanen1995.LabeledMaterialCuts

/-! # The actual open disks on a common subsequence and their marked limits -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology Metric ProperImmersedSurfaceSlice
open scoped ContDiff Manifold ENNReal

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M]
    [BorelSpace M] [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {S : ℕ → ProperImmersedSurfaceSlice M E}
    {p : E} {r s η : ℝ} {m : ℕ} {V : Fin m → Measure (SurfaceVarifoldPoint E)}

/-- In the open-ball convention each actual piece is an open disk.
The position–plane markings, the ordinary Hausdorff measures of the
embedded images, and the quantitative area bounds use the same labels. -/
public theorem HasEmbeddedComponentSequence.open_window_labels
    (h : HasEmbeddedComponentSequence S p (r/4) s η V)
    (hsm : ∀ n, ContMDiff IP 𝓘(ℝ, E) ∞ (S n).position)
    (h3 : ∀ n i, ContDiffOn ℝ 3 ((S n).position ∘ (S n).inverse i) ((S n).charts i).target) :
    ∃ (φ : ℕ → ℕ) (t : ℕ → ℝ) (D : ℕ → Fin m → Set M),
      StrictMono φ ∧ Tendsto t atTop (𝓝 s) ∧
      (∀ i, let X := S (φ i)
        t i ∈ Ioo (r/4) (r/2) ∧ Pairwise (Disjoint on D i) ∧
        (⋃ j, D i j) = X.position ⁻¹' ball p (t i) ∧
        (∑ j, X.partVarifold (D i j)) = X.varifold.restrict (Prod.fst ⁻¹' ball p (t i)) ∧
        ∀ j, IsOpen (D i j) ∧ IsEmbedding ((D i j).domRestrict X.position) ∧
          Nonempty (↥(D i j) ≃ₜ ↥(ball (0:ℂ) 2)) ∧
          Nonempty (↥(X.position '' D i j) ≃ₜ ↥(ball (0:ℂ) 2)) ∧
          ∀ z ∈ closedBall p (t i), ∀ b ∈ Ioc (0:ℝ) (t i),
            (μHE[2] : Measure E).real (X.position '' D i j ∩ ball z b) <
              Real.pi*(1+η)*b^2) ∧
      (∀ j, VagueMeasureTendsto (fun i ↦ (S (φ i)).partVarifold (D i j)) atTop (V j)) ∧
      ∀ j, VagueMeasureTendsto (fun i ↦
        (μHE[2] : Measure E).restrict ((S (φ i)).position '' D i j))
        atTop (surfaceVarifoldMass (V j)) := by
  obtain ⟨φ,t,A,hφ,ht,hl,hv,_⟩ := h.complete_labels
  let D (i : ℕ) (j : Fin m) := A i j ∩ (S (φ i)).position ⁻¹' ball p (t i)
  have hD (i j) := (hl i).2.1.open_disk_measures (h3 _) j ((hl i).2.2.2.2.2 j).1
  refine ⟨φ,t,D,hφ,ht,?_,?_,?_⟩
  · intro i X
    obtain ⟨hi,hc,hd,hcov,_,he⟩ := hl i
    have hd' : Pairwise (Disjoint on D i) :=
      fun j l hjl ↦ (hd hjl).mono inter_subset_left inter_subset_left
    have hcov' : (⋃ j, D i j) = X.position ⁻¹' ball p (t i) := by
      unfold D X
      rw [← iUnion_inter,hcov,inter_eq_self_of_subset_right (preimage_mono ball_subset_closedBall)]
    refine ⟨hi,hd',hcov',?_,?_⟩
    · let f := fun x ↦ (X.position x,X.tangentPlane x)
      have hf : Measurable f := X.proper.continuous.measurable.prodMk X.continuous_tangentPlane.measurable
      change (∑ j, (X.area.restrict (D i j)).map f) =
        (X.area.map f).restrict (Prod.fst ⁻¹' ball p (t i))
      rw [Measure.restrict_map hf (measurable_fst measurableSet_ball)]
      change _ = (X.area.restrict (X.position ⁻¹' ball p (t i))).map f
      rw [← hcov',Measure.restrict_iUnion hd' (fun j ↦ (hc.open_part j).measurableSet),
        Measure.map_sum hf.aemeasurable,Measure.sum_fintype]
    intro j
    obtain ⟨ho,hf,hU,hI⟩ := hc.open_disks (hsm _) j (he j).1
    refine ⟨ho,hf,hU,hI,?_⟩
    intro z hz b hb
    have ha : (μHE[2] : Measure E).restrict (X.position '' D i j) =
        surfaceVarifoldMass (X.partVarifold (A i j)) := (hD i j).2
    rw [measureReal_def,inter_comm,← Measure.restrict_apply measurableSet_ball,ha,
      mass_part _ _ measurableSet_ball]
    exact (he j).2 z hz b hb
  · intro j
    unfold D
    simp_rw [fun i ↦ (hD i j).1]
    exact hv j
  intro j
  unfold D
  simp_rw [fun i ↦ (hD i j).2]
  exact (hv j).surfaceVarifoldMass

end LeanGeometry.Ilmanen1995
