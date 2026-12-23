import LeanGeometry.Compat.Varifold.Plane

open MeasureTheory Set LeanGeometry.GMT LeanGeometry.GMT.Varifold LeanGeometry.Compat
open scoped ENNReal NNReal

namespace P6Independent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ}

-- The linear plane has the correct full joint law in both models, and actual integrability.
theorem linear (P : OpenGA.Grassmannian E m) :
    planeVarifold P = (μHE[m].restrict (P.plane : Set E)).map (fun x ↦ (x, P)) ∧
    toPaperLib (planeVarifold P) =
      (μHE[m].restrict (P.plane : Set E)).map (fun x ↦ (x, P.plane.starProjection)) ∧
    weight (planeVarifold P) = (volume : Measure P.plane).map (Subtype.val : P.plane → E) ∧
    planeVarifold P ≠ 0 ∧ IsIntegralOn univ (planeVarifold P) ∧
    ∀ X : E → E, ContDiff ℝ 1 X → HasCompactSupport X →
      Integrable (LeanGeometry.GMT.Varifold.tangentialDivergence X) (planeVarifold P) ∧
      (∫ p, LinearMap.trace ℝ E
        (p.2.projection.comp (fderiv ℝ X p.1)).toLinearMap ∂planeVarifold P) = 0 := by
  refine ⟨rfl, toPaperLib_planeVarifold P, (weight_planeVarifold P).trans
    (restrict_plane_eq_map_volume P), planeVarifold_ne_zero P,
    isIntegralOn_planeVarifold P, ?_⟩
  intro X hX hc
  have hs := isStationaryOn_planeVarifold P
  have test : IsTestFieldOn univ X := ⟨hX, hc, subset_univ _⟩
  exact ⟨hs.1.integrable_tangentialDivergence test, hs.2 test⟩

-- Dimension zero gives an actual unit atom, regardless of the ambient dimension.
theorem point (P : OpenGA.Grassmannian E 0) :
    planeVarifold P = Measure.dirac (0, P) ∧
    IsIntegralOn univ (Measure.dirac (0, P)) ∧ IsStationaryOn univ (Measure.dirac (0, P)) := by
  have hP : P.plane = ⊥ := Submodule.finrank_eq_zero.mp P.finrank_plane
  have hp : planeVarifold P = Measure.dirac (0, P) := by
    rw [planeVarifold, hP, Submodule.bot_coe, Measure.restrict_singleton]
    simp [Measure.map_dirac]
  rw [← hp]
  exact ⟨rfl, isIntegralOn_planeVarifold P, isStationaryOn_planeVarifold P⟩

-- The full-rank linear plane gives ambient volume.
example : ∃ P : OpenGA.Grassmannian E (Module.finrank ℝ E),
    weight (planeVarifold P) = volume ∧ IsStationaryOn univ (planeVarifold P) ∧
    IsIntegralOn univ (planeVarifold P) := by
  let P : OpenGA.Grassmannian E (Module.finrank ℝ E) := ⟨⊤, finrank_top ℝ E⟩
  refine ⟨P, ?_, isStationaryOn_planeVarifold P, isIntegralOn_planeVarifold P⟩
  rw [weight_planeVarifold, show P.plane = ⊤ from rfl, Submodule.top_coe,
    Measure.restrict_univ, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]

#print axioms linear
#print axioms point
end P6Independent
