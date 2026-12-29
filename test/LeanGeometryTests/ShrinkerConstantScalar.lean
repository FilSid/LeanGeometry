module

import LeanGeometry.Geometry.Kahler.ConstantScalar
import LeanGeometry.Geometry.Kahler.RicciShrinker
import LeanGeometry.Geometry.Kahler.ProductScalar
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler
open scoped Manifold ContDiff

-- The compact case has no splitting, flow, curvature sign or normalization premise.
example {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [CompactSpace X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a c : ℝ}
    (h : IsKahlerRicciShrinker w f a) (hc : ∀ x, h.positive.scalar x = c) :
    h.positive.ricci = a • w ∧ ∀ x y, f x = f y := by
  have hw : IsKahler w := h.positive
  have he := h.equation
  rw [IsPositiveForm.ricci_eq] at he
  have hc' (x : X) : scalarCurvature w hw x = c := by
    simpa only [IsPositiveForm.scalar_eq] using hc x
  obtain ⟨hE,hf⟩ := einstein_of_constant_scalar hw he hc'
  refine ⟨by rwa [IsPositiveForm.ricci_eq], fun x y ↦ ?_⟩
  obtain ⟨d,hd⟩ := hf x
  rw [PreconnectedSpace.connectedComponent_eq_univ] at hd
  exact (hd x (Set.mem_univ x)).trans (hd y (Set.mem_univ y)).symm

assert_no_sorry LeanGeometry.Kahler.einstein_of_constant_scalar

example {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {w b : ↥(closedForms n X)} {c : ℝ} (hw : IsKahler w) (he : IsExactForm b)
    (hc : ∀ x, metricTrace hw b x = c) : metricTrace hw b = 0 :=
  metricTrace_eq_zero_of_constant_of_exact hw he hc

assert_no_sorry LeanGeometry.Kahler.metricTrace_eq_zero_of_constant_of_exact
