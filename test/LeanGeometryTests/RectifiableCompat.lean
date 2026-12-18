module

import LeanGeometry.Compat.Rectifiable.Surface
import Mathlib.Util.AssertNoSorry

/-! Both directions of the surface comparison are available from one import. -/

open LeanGeometry.Compat LeanGeometry.Ilmanen1995

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {A : Set E}

example (h : IsCountablySurfaceRectifiable A) : TauCeti.CountablyRectifiable 2 A :=
  (isCountablySurfaceRectifiable_iff A).mp h

example (h : TauCeti.CountablyRectifiable 2 A) : IsCountablySurfaceRectifiable A :=
  (isCountablySurfaceRectifiable_iff A).mpr h

assert_no_sorry LeanGeometry.Compat.isCountablySurfaceRectifiable_iff
