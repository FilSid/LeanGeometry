module

import LeanGeometry.Bridges.Kahler.ShrinkerCover
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA
open scoped ContDiff Manifold

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [T3Space Y]
    {p : Y → X} (hp : IsCoveringMap p)
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

local notation "V" => (Fin n → ℂ)
local notation "L" => IsCoveringMap.isLocalHomeomorph hp
local notation "CY" => IsLocalHomeomorph.chartedSpaceComap (H := V) L
local notation "MY" => IsLocalHomeomorph.isManifold_chartedSpaceComap (I := 𝓘(ℂ, V)) (n := ω) L

example (hw : IsPositiveForm w) (hc : IsCompleteMetric w) :
    letI := CY
    letI := MY
    IsCompleteMetric (liftClosed L w) :=
  isCompleteMetric_liftClosed hp hw hc

example (hs : IsKahlerRicciShrinker w f a) :
    letI := CY
    letI := MY
    IsKahlerRicciShrinker (liftClosed L w) (liftPotential L f) a :=
  hs.lift_cover hp

example (hs : IsKahlerRicciShrinker w f a)
    (hRic : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    letI := CY
    letI := MY
    ∃ hl : IsKahlerRicciShrinker (liftClosed L w) (liftPotential L f) a,
      (∀ (e : Chart n Y) z, z ∈ e.val.target → ∀ v : V,
        0 ≤ hl.positive.ricci.val e z ![v, Complex.I • v]) ∧
      ∀ y : Y, liftPotential L f y = f (p y) :=
  ⟨hs.lift_cover hp, hs.ricci_nonneg_lift_cover hp hRic, liftPotential_apply L f⟩

assert_no_sorry isCompleteMetric_liftClosed
assert_no_sorry IsKahlerRicciShrinker.lift_cover
assert_no_sorry IsKahlerRicciShrinker.ricci_nonneg_lift_cover
