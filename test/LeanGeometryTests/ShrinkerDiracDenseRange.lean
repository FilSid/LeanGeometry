module

import LeanGeometry.Bridges.Kahler.DiracDenseRange
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler LeanGeometry.Kahler.PolySection
open scoped ContDiff Manifold InnerProductSpace

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

example (hw : IsPositiveForm w) (ha : 0 < a)
    (hRic : hw.ricci + ddC n X f = a • w) :
    DenseRange (gradeDirac hw f 0) :=
  denseRange_gradeDirac_of_ricci_add_ddC_eq hw ha hRic

example (hs : IsKahlerRicciShrinker w f a) :
    DenseRange (gradeDirac hs.positive f 0) :=
  denseRange_gradeDirac hs

assert_no_sorry PolySection.denseRange_gradeDirac

assert_no_sorry PolySection.denseRange_gradeDirac_of_ricci_add_ddC_eq
