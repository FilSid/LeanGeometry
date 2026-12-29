module

import LeanGeometry.Bridges.Kahler.DiracAdjointEnergy
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler LeanGeometry.Kahler.PolySection

open KAWA Matrix LeanGeometry.Exterior Filter MeasureTheory
open scoped ContDiff Manifold Topology InnerProductSpace

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {w : ↥(closedForms n X)} {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "V" => (Fin n → ℂ)
local notation "W" => (Finset (Fin n) → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

example (u v : PolySection hw f) :
    Integrable (u.barPair v) (hw.weightedVolume f) :=
  barPair_integrable u v

example (u v : PolySection hw f) :
    Integrable (u.degreePair v) (hw.weightedVolume f) :=
  degreePair_integrable u v

variable {a : ℝ}

example (hw : IsPositiveForm w)
    (hRic : hw.ricci + ddC n X f = a • w) (u v : PolySection hw f) :
    ⟪dirac hw f u, dirac hw f v⟫_ℂ =
      (∫ x, u.barPair v x ∂hw.weightedVolume f) +
      (a : ℂ) * ∫ x, u.degreePair v x ∂hw.weightedVolume f :=
  inner_dirac_dirac_of_ricci_add_ddC_eq hw hRic u v

example (hs : IsKahlerRicciShrinker w f a) (u v : PolySection hs.positive f) :
    ⟪dirac hs.positive f u, dirac hs.positive f v⟫_ℂ =
      (∫ x, u.barPair v x ∂hs.positive.weightedVolume f) +
      (a : ℂ) * ∫ x, u.degreePair v x ∂hs.positive.weightedVolume f :=
  inner_dirac_dirac hs u v

example (hw : IsPositiveForm w)
    (hRic : hw.ricci + ddC n X f = a • w) (u : PolySection hw f) :
    ‖dirac hw f u‖ ^ 2 =
      (∫ x, (u.barPair u x).re ∂hw.weightedVolume f) +
      a * ∫ x, (u.degreePair u x).re ∂hw.weightedVolume f :=
  norm_sq_dirac_of_ricci_add_ddC_eq hw hRic u

example (hs : IsKahlerRicciShrinker w f a) (u : PolySection hs.positive f) :
    ‖dirac hs.positive f u‖ ^ 2 =
      (∫ x, (u.barPair u x).re ∂hs.positive.weightedVolume f) +
      a * ∫ x, (u.degreePair u x).re ∂hs.positive.weightedVolume f :=
  norm_sq_dirac hs u

assert_no_sorry LeanGeometry.Kahler.PolySection.barPair_integrable
assert_no_sorry LeanGeometry.Kahler.PolySection.degreePair_integrable
assert_no_sorry LeanGeometry.Kahler.PolySection.inner_dirac_dirac
assert_no_sorry LeanGeometry.Kahler.PolySection.norm_sq_dirac

assert_no_sorry PolySection.inner_dirac_dirac_of_ricci_add_ddC_eq
assert_no_sorry PolySection.norm_sq_dirac_of_ricci_add_ddC_eq
