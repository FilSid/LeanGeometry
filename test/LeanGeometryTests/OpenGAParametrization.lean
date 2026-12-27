module

import OpenGALib.GeometricMeasureTheory.Varifold.AreaEnergy
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Util.AssertNoSorry

/-! Parametrized varifolds on compact subsets of the Euclidean plane. -/

open MeasureTheory OpenGA OpenGA.Varifold
open scoped ENNReal

private abbrev Domain := EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K : Set Domain}

example (P : Grassmannian E 2) (x : E) :
    P.projection (P.projection x) = P.projection x ∧
      LinearMap.trace ℝ E P.projection.toLinearMap = 2 :=
  ⟨(P.projection_eq_self_iff _).mpr (P.projection_mem _), by simpa using P.trace_projection⟩

-- The identity parametrization gives ordinary area.
example (hK : IsCompact K) :
    (ofParametrization (ContinuousLinearMap.id ℝ Domain) (ContinuousLinearMap.id ℝ Domain).contDiff
      K (linearSurfaceTangentLift _ Function.injective_id)
      (finite_area_of_isCompact (ContinuousLinearMap.id ℝ Domain).contDiff hK)).mass =
        volume K := by
  rw [mass_ofParametrization]
  have hj (x : Domain) : surfaceJacobian (ContinuousLinearMap.id ℝ Domain) x = 1 := by
    apply NNReal.eq
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    rw [surfaceJacobian_eq_areaDensity _ _ b]
    simp [areaDensity, b.orthonormal.2 (show (0 : Fin 2) ≠ 1 by decide)]
  simp only [hj]
  simp

-- The density inequality is sharp on a frame and strict after doubling just one axis.
example (b : OrthonormalBasis (Fin 2) ℝ Domain) :
    areaDensity (b 0) (b 1) = energyDensity (b 0) (b 1) ∧
    areaDensity (b 0) ((2 : ℝ) • b 1) < energyDensity (b 0) ((2 : ℝ) • b 1) := by
  constructor
  · rw [areaDensity_eq_energyDensity_iff]
    exact ⟨b.orthonormal.2 (by decide), by simp⟩
  · refine lt_of_le_of_ne (areaDensity_le_energyDensity _ _) ?_
    intro heq
    have hnorm := ((areaDensity_eq_energyDensity_iff _ _).mp heq).2
    norm_num [norm_smul] at hnorm

-- No separate integrability or finite-area assumptions are needed here.
example (L : Domain →L[ℝ] E) (hL : Function.Injective L) (hK : IsCompact K)
    (b : OrthonormalBasis (Fin 2) ℝ Domain) :
    (ofParametrization L L.contDiff K (linearSurfaceTangentLift L hL)
      (finite_area_of_isCompact L.contDiff hK)).mass ≤
        ENNReal.ofReal ((volume K).toReal * energyDensity (L (b 0)) (L (b 1))) := by
  have h := mass_ofParametrization_le_energy L L.contDiff K (linearSurfaceTangentLift L hL)
    (finite_area_of_isCompact L.contDiff hK) b (by
      simp only [ContinuousLinearMap.fderiv]
      exact integrableOn_const hK.measure_lt_top.ne)
  simpa only [ContinuousLinearMap.fderiv, setIntegral_const, smul_eq_mul, Measure.real] using h

-- At a constant map every point has zero Jacobian. Any fixed plane is a valid lift.
private noncomputable def liftAt (x : E) (P : Grassmannian E 2) :
    SurfaceTangentLift (fun _ : Domain => x) where
  plane := fun _ => P
  measurable_plane := measurable_const
  plane_eq_range y h := by
    exfalso
    apply h
    apply NNReal.eq
    rw [surfaceJacobian_eq_areaDensity _ _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
    simp [areaDensity]

example (x : E) (P Q : Grassmannian E 2) (hK : IsCompact K) :
    ofParametrization (fun _ : Domain => x) contDiff_const K (liftAt x P)
      (finite_area_of_isCompact contDiff_const hK) =
    ofParametrization (fun _ : Domain => x) contDiff_const K (liftAt x Q)
      (finite_area_of_isCompact contDiff_const hK) :=
  ofParametrization_independent_of_lift _ _ _ _ _ _

assert_no_sorry OpenGA.Grassmannian.trace_projection
assert_no_sorry OpenGA.Varifold.mass_ofParametrization
assert_no_sorry OpenGA.Varifold.ofWeightedMap_eq_of_plane_eq
assert_no_sorry OpenGA.Varifold.ofParametrization_independent_of_lift
assert_no_sorry OpenGA.Varifold.mass_ofParametrization_le_energy
assert_no_sorry OpenGA.areaDensity_eq_energyDensity_iff
