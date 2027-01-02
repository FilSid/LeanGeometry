module

import LeanGeometry.MeanCurvatureFlow.TangentFlow.UnitComponents
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenWindowGraphDisks

open LeanGeometry.Ilmanen1995
open Filter Function Set MeasureTheory Topology Metric ProperImmersedSurfaceSlice
open scoped ContDiff Manifold ENNReal

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    [BorelSpace E] [Nonempty M] {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {ν μ : ℝ → Measure E} {Λ : Measure E} [Λ.Regular]
    {p y : E} {θ : E → ℝ} {F : ℝ × M → E} {ρ : ℝ → Measure M} {k t : ℕ → ℝ}
    {A : Set E} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
    {D d T C ε a r R : ℝ} {B : ℝ → ℝ}

local notation "coeff" => ((3 + 8192 * 4) * 67108864 : ℝ)

private theorem actual_window
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F ρ y T k t S W (ν (-1)) Λ C B)
    (hd : d ≤ D) (hε : ε ∈ Ioc 0 (windowTolerance D))
    (hp : p ∈ (ν (-1)).support) (hR : 0 < R) (hr : r ∈ Ioc 0 (ε/R))
    (hb : ball p r ⊆ ball 0 R)
    (hm : Λ (ball p r) < ENNReal.ofReal (ε^2)) :
    ∃ n : ℕ, 0 < n ∧ ∃ s ∈ Ioo (r/4) (r/2),
      ∃ (V : Fin n → Measure (SurfaceVarifoldPoint E))
        (φ : ℕ → ℕ) (u : ℕ → ℝ) (D₀ : ℕ → Fin n → Set M),
        StrictMono φ ∧ Tendsto u atTop (𝓝 s) ∧
        (∀ i, let X := S (φ i)
          u i ∈ Ioo (r/4) (r/2) ∧ Pairwise (Disjoint on D₀ i) ∧
          (⋃ j, D₀ i j) = X.position ⁻¹' ball p (u i) ∧
          ∀ j, IsEmbedding ((D₀ i j).domRestrict X.position) ∧
            Nonempty (↥(D₀ i j) ≃ₜ ↥(ball (0:ℂ) 2)) ∧
            ∀ z ∈ closedBall p (u i), ∀ b ∈ Ioc (0:ℝ) (u i),
              (μHE[2] : Measure E).real (X.position '' D₀ i j ∩ ball z b) <
                Real.pi*(1+windowExcess D ε)*b^2) ∧
        (∀ j, VagueMeasureTendsto (fun i ↦ (S (φ i)).partVarifold (D₀ i j)) atTop (V j)) ∧
        (∀ j, VagueMeasureTendsto (fun i ↦
          (μHE[2] : Measure E).restrict ((S (φ i)).position '' D₀ i j))
          atTop (surfaceVarifoldMass (V j))) ∧
        (∑ j, V j) = W.restrict (Prod.fst ⁻¹' ball p s) ∧
        HasConcentricGraphDisks W p r (s/819200) (coeff*ε) V := by
  obtain ⟨n,hn,_,s,hs,V,hseq,_,hsum,_,hg⟩ := h.window_graph_disks hsel hd hε hp hR hr hb hm
  have hsm := hsel.1.2.2.2.1
  obtain ⟨φ,u,D₀,hφ,hu,hD,hv,hμ⟩ := hseq.open_window_labels
    (fun i ↦ (hsm i).2.2.2.2.1) (fun i ↦ (hsm i).2.2.2.2.2.1)
  refine ⟨n,hn,s,hs,V,φ,u,D₀,hφ,hu,?_,hv,hμ,hsum,hg⟩
  intro i
  obtain ⟨hi,hdi,hcov,_,he⟩ := hD i
  exact ⟨hi,hdi,hcov,fun j ↦ ⟨(he j).2.1,(he j).2.2.1,(he j).2.2.2.2⟩⟩

assert_no_sorry window_budget
assert_no_sorry integral_majorant_le_euler
assert_no_sorry exists_window_cut
assert_no_sorry IsCoveringMaterialCut.component_majorant_lt
assert_no_sorry IsCoveringMaterialCut.window_of_outer
assert_no_sorry exists_embedded_window_of_control
assert_no_sorry IsWindowCut.unzoom
assert_no_sorry exists_joint_window_sequence
assert_no_sorry exists_compact_window_radii
assert_no_sorry RadialCoareaKernel.ae_hasWindowControl
assert_no_sorry exists_unit_window_cut
assert_no_sorry exists_window_cut_at_scale
assert_no_sorry HasIntegralGaussianBlowup.eventually_window_cuts
assert_no_sorry HasIntegralGaussianBlowup.window_sequence
assert_no_sorry HasIntegralGaussianBlowup.window_graph_disks
assert_no_sorry CollaredRegion.open_disk_of_outer_coordinates
assert_no_sorry IsComponentLabeling.open_disks
assert_no_sorry IsComponentLabeling.open_disk_measures
assert_no_sorry HasEmbeddedComponentSequence.open_window_labels
assert_no_sorry actual_window

end LeanGeometryTests.IlmanenWindowGraphDisks
