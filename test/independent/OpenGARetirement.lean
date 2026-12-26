import OpenGALib.GeometricMeasureTheory.Varifold.Parametrization
import Mathlib.Analysis.Calculus.ContDiff.Basic

#check OpenGA.Varifold.testIntegral_ofParametrization

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E) (hL : Function.Injective L)
    (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (φ : CompactlySupportedContinuousMap (E × OpenGA.Grassmannian E 2) ℝ) :
    open OpenGA.Varifold in
    (ofParametrization L L.contDiff K (linearSurfaceTangentLift L hL)
      (finite_area_of_isCompact L.contDiff hK)).testIntegral φ =
      OpenGA.areaDensity (L (b 0)) (L (b 1)) *
        ∫ x in K, φ (L x, (linearSurfaceTangentLift L hL).plane x) := by
  rw [OpenGA.Varifold.testIntegral_ofParametrization]
  simp_rw [OpenGA.Varifold.surfaceJacobian_eq_areaDensity _ _ b, ContinuousLinearMap.fderiv]
  exact MeasureTheory.integral_const_mul _ _
