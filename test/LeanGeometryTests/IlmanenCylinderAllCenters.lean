module

import LeanGeometry.Ilmanen1995.CylinderAllCenters
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Positivity

namespace LeanGeometryTests.IlmanenCylinderAllCenters

open LeanGeometry.Ilmanen1995
open ShrinkingCylinder Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- Consume the estimate at every center and every positive tolerance
below the same threshold, with no exceptional set or energy hypothesis. -/
private theorem every_cap :
    ∃ δ ∈ Ioc (0:ℝ) (windowTolerance 8),
      ∀ k : ℕ → ℝ, (∀ n, 0 < k n) → Tendsto k atTop (𝓝 0) →
      ∃ (j : ℕ → ℕ) (t : ℕ → ℝ) (X : Type) (f : X → E) (A : EmbeddedShrinkerChartAtlas E),
        StrictMono j ∧ Tendsto t atTop (𝓝 (-1)) ∧
        ∀ z ∈ cylinder (radius 0),
          Nat.card (f ⁻¹' {z}) = 1 ∧ Nat.card (A.immersion ⁻¹' {z}) = 1 ∧
          ∀ ε ∈ Ioc 0 δ, ∀ r ∈ Ioc 0 (ε / (‖z‖ + 4)), ∃ s ∈ Ioo (r/4) (r/2),
            ∃ (φ : ℕ → ℕ) (u : ℕ → ℝ), StrictMono φ ∧ Tendsto u atTop (𝓝 s) ∧
              ∀ n, let Z := cylinder (Real.sqrt (-2*t (φ n))) ∩ ball z (u n)
                Nonempty (↥Z ≃ₜ ↥(ball (0:ℂ) 2)) ∧
                ∀ w ∈ closedBall z (u n), ∀ b ∈ Ioc (0:ℝ) (u n),
                  (μHE[2] : Measure E).real (Z ∩ ball w b) / (Real.pi*b^2) <
                    1+windowExcess 8 ε := by
  obtain ⟨_,_,_,_,D,_,htol,H⟩ := quantitative_exhaustion_all_centers
  let δ := branchedConcentrationThreshold D
  refine ⟨δ,htol,?_⟩
  intro k hk hz
  obtain ⟨j,t,θ,X,top,ch,f,A,i,hj,ht,_,_,_,_,_,_,_,_,_,_,_,hall⟩ := H k hk hz
  refine ⟨j,t,X,f,A,hj,ht,?_⟩
  intro z hz'
  rw [← range_slice (radius_pos zero_lt_one)] at hz'
  obtain ⟨p,rfl⟩ := hz'
  have hδ : 0 < δ := htol.1
  have h₀ := hall δ ⟨hδ,le_rfl⟩ p _ ⟨div_pos hδ (by positivity),le_rfl⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hf,hA⟩ := h₀
  refine ⟨hf,hA,?_⟩
  intro ε hε r hr
  obtain ⟨s,hs,_,φ,u,_,hφ,hu,hi,_⟩ := hall ε hε p r hr
  refine ⟨s,hs,φ,u,hφ,hu,?_⟩
  intro n Z
  obtain ⟨_,_,_,hdisk,_,harea⟩ := (hi n).2.1.2.2.2.2 0
  rw [(hi n).2.2.2] at hdisk harea
  exact ⟨hdisk,harea⟩

assert_no_sorry second_sq_of_range
assert_no_sorry selected_curvature_measure
assert_no_sorry limit_curvature_measure
assert_no_sorry no_concentration
assert_no_sorry all_centers
assert_no_sorry quantitative_exhaustion_all_centers
assert_no_sorry every_cap

end LeanGeometryTests.IlmanenCylinderAllCenters
