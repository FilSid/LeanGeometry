module

import OpenGALib.GeometricMeasureTheory.Varifold.Parametrization
import Mathlib.Util.AssertNoSorry

#check OpenGA.Varifold.testIntegral_ofParametrization

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : EuclideanSpace ℝ (Fin 2) → E) (hf : ContDiff ℝ 1 f)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (P Q : OpenGA.Varifold.SurfaceTangentLift f)
    (hfinite : (∫⁻ x in Ω, (OpenGA.Varifold.surfaceJacobian f x : ENNReal)) < ⊤)
    (φ : CompactlySupportedContinuousMap (E × OpenGA.Grassmannian E 2) ℝ) :
    open OpenGA.Varifold in
    (ofParametrization f hf Ω P hfinite).testIntegral φ =
      ∫ x in Ω, (surfaceJacobian f x : ℝ) * φ (f x, Q.plane x) := by
  -- The two lifts may disagree where the Jacobian vanishes.
  rw [OpenGA.Varifold.ofParametrization_independent_of_lift f hf Ω P Q hfinite]
  exact OpenGA.Varifold.testIntegral_ofParametrization f hf Ω Q hfinite φ

assert_no_sorry OpenGA.Varifold.testIntegral_ofParametrization
assert_no_sorry OpenGA.Varifold.ofParametrization_independent_of_lift
