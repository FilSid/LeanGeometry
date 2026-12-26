module

public import LeanGeometry.Analysis.PDE.GaussianPoincare
-- Keep the calculus interfaces previously exposed by the interpolation proof.
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Gaussian energy estimates

`PDE.GaussianPoincare.gaussian_poincare_full` bounds Gaussian variance by
`2 * t` times the weighted Dirichlet energy of a smooth compactly supported function.
-/
