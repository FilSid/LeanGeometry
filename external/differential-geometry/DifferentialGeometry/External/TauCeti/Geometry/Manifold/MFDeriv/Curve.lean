/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified 2026-12 by the DifferentialGeometry project (Apache-2.0 §4(b) change notice): adapted to Lean 4.36.0 and Mathlib v4.36.0;
statements unchanged unless listed; see this package's MODIFICATIONS.md. -/
/- Modified by LeanGeometry on 2026-12-26. Re-export Tau Ceti and preserve the three names that moved to the root namespace.
See the package MODIFICATIONS.md for the source and checks. -/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve

public section

open scoped Manifold

namespace TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {γ : 𝕜 → M} [IsManifold I 1 M]

/-- The within-domain velocity lift of a `C¹` curve is continuous on a domain with unique
manifold derivatives. -/
theorem ContMDiffOn.continuousOn_curveVelocityLiftWithin {u : Set 𝕜}
    (hγ : ContMDiffOn 𝓘(𝕜, 𝕜) I 1 γ u)
    (hu : UniqueMDiffOn 𝓘(𝕜, 𝕜) u) :
    ContinuousOn (curveVelocityLiftWithin I γ u) u :=
  _root_.ContMDiffOn.continuousOn_curveVelocityLiftWithin hγ hu

/-- The velocity lift of a `C¹` curve is continuous on an open parameter set. The openness
ensures that the unrestricted velocity in `curveVelocityLift` agrees with the derivative within
the parameter set. -/
theorem ContMDiffOn.continuousOn_curveVelocityLift {u : Set 𝕜}
    (hγ : ContMDiffOn 𝓘(𝕜, 𝕜) I 1 γ u) (hu : IsOpen u) :
    ContinuousOn (curveVelocityLift I γ) u :=
  _root_.ContMDiffOn.continuousOn_curveVelocityLift hγ hu

/-- The unrestricted case of `ContMDiffOn.continuousOn_curveVelocityLift`. -/
theorem ContMDiff.continuous_curveVelocityLift
    (hγ : ContMDiff 𝓘(𝕜, 𝕜) I 1 γ) : Continuous (curveVelocityLift I γ) :=
  _root_.ContMDiff.continuous_curveVelocityLift hγ

end TauCeti.Manifold
