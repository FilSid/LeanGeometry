module

import LeanGeometry.Compat.Rectifiable.Cone

open Filter MeasureTheory Metric Set Topology LeanGeometry.GMT LeanGeometry.Compat
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}
    {P : OpenGA.Grassmannian E m} {x : E} {M : Set E}

-- Unpack the PaperLib condition. Keep the same P and demand arbitrary positive apertures.
example (hm : 0 < m) (h : HasUnitTangentAt M x P) :
    Module.finrank ℝ P.plane = m ∧
    0 < limsup (fun r : ℝ ↦ μHE[m] (M ∩ closedBall x r) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) r)) (𝓝[>] 0) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun r : ℝ ↦
      μHE[m] {y ∈ M ∩ closedBall x r | ε * dist y x <
        dist (y - x) (P.projection (y - x))} /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) r)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hd, hpos, hcone⟩ := approximateTangentPlaneAt_of_unit hm h
  refine ⟨hd, hpos, fun ε hε ↦ ?_⟩
  simpa only [OpenGA.Grassmannian.projection, Submodule.dist_starProjection_eq_infDist]
    using hcone ε hε

-- A caller with a plane field does not need to reselect an unrelated plane.
example (hm : 0 < m) {F : E → OpenGA.Grassmannian E m}
    (h : ∀ᵐ y ∂μHE[m], y ∈ M → HasUnitTangentAt M y (F y)) :
    ∀ᵐ y ∂μHE[m], y ∈ M → ∃ W : Submodule ℝ E,
      IsApproximateTangentPlaneAt m M y W ∧ W.starProjection = (F y).projection := by
  filter_upwards [h] with y hy
  intro hyM
  exact ⟨(F y).plane, approximateTangentPlaneAt_of_unit hm (hy hyM), rfl⟩

-- Neither positivity of dimension nor positivity of density follows from the cone bound alone.
example (P : OpenGA.Grassmannian E m) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun r : ℝ ↦
      μHE[m] {y ∈ (∅ : Set E) ∩ closedBall 0 r |
        ε * dist y 0 < infDist (y - 0) (P.plane : Set E)} /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) r)) (𝓝[>] 0) (𝓝 0)) ∧
    ¬ IsApproximateTangentPlaneAt m (∅ : Set E) 0 P.plane := by
  refine ⟨fun ε _ ↦ ?_, not_isApproximateTangentPlaneAt_empty _ _ _⟩
  simp

-- Endpoint m=0 has a valid plane blow-up, but the bridge asks for positive m.
example :
    ∃ Q : OpenGA.Grassmannian ℝ 0, HasUnitTangentAt (Q.plane : Set ℝ) 0 Q ∧
      ¬ 0 < Module.finrank ℝ Q.plane := by
  let Q : OpenGA.Grassmannian ℝ 0 := ⟨⊥, by simp⟩
  have h := hasUnitTangentAt_plane (P := Q) Q.plane.zero_mem
  fail_if_success have := approximateTangentPlaneAt_of_unit (by decide) h
  exact ⟨Q, h, by rw [Q.finrank_plane]; exact lt_irrefl _⟩

#print axioms LeanGeometry.Compat.approximateTangentPlaneAt_of_unit
