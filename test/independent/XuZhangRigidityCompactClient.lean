module

import LeanGeometry.Geometry.Kahler.ConstantScalar
import LeanGeometry.Bridges.Kahler.ShrinkerRealScalar
import LeanGeometry.Geometry.Kahler.RicciShrinker
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold

namespace RigidityReview

-- A constant trace on any compact Kähler manifold vanishes for an exact form.
example {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {w b : ↥(closedForms n X)} (hw : IsKahler w) (he : IsExactForm b)
    {c : ℝ} (hc : ∀ x, metricTrace hw b x = c) :
    metricTrace hw b = 0 :=
  metricTrace_eq_zero_of_constant_of_exact hw he hc

-- Disconnected compact manifolds need only componentwise constancy of the potential.
theorem compact_factor {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [CompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a c : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hc : ∀ x, metricScalarAt (realMetricOfPositive w hs.positive) x = c) :
    hs.positive.ricci = a • w ∧ ∀ x y, y ∈ connectedComponent x → f x = f y := by
  have hc' (x : X) : scalarCurvature w hs.positive x = c / 2 := by
    have ht := hs.positive.metricScalarAt_eq_two_mul_scalar
      (realMetricOfPositive_inner w hs.positive) x
    rw [hc, hs.positive.scalar_eq] at ht
    exact (eq_div_iff_mul_eq two_ne_zero).mpr ((mul_comm _ _).trans ht.symm)
  have he := hs.equation
  rw [hs.positive.ricci_eq] at he
  obtain ⟨hE, hU⟩ := einstein_of_constant_scalar hs.positive he hc'
  refine ⟨hs.positive.ricci_eq.trans hE, ?_⟩
  intro x y hy
  obtain ⟨b, hb⟩ := hU x
  exact (hb x mem_connectedComponent).trans (hb y hy).symm

assert_no_sorry compact_factor
#print axioms compact_factor
#print axioms LeanGeometry.Kahler.metricTrace_eq_zero_of_constant_of_exact
#print axioms LeanGeometry.Kahler.einstein_of_constant_scalar

end RigidityReview
