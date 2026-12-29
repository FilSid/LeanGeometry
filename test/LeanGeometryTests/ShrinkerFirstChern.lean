module

import LeanGeometry.Geometry.Kahler.ShrinkerFirstChern
import Mathlib.Util.AssertNoSorry

/-! The compact Ricci equation gives the normalized first Chern class,
including for zero-dimensional shrinkers. -/

open KAWA LeanGeometry.Kahler
open scoped ContDiff Manifold

section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

example (hw : IsKahler w) (he : ricciForm w hw + ddC n X f = a • w) :
    firstChernClass w hw = (a / (2 * Real.pi)) • classOf n X w :=
  firstChernClass_eq_smul_of_ricciForm_add_ddC hw he

example (hw : IsKahler w) (he : ricciForm w hw + ddC n X f = a • w) (ha : 0 < a) :
    firstChernClass w hw ∈ kahlerCone n X :=
  firstChernClass_mem_kahlerCone_of_ricciForm_add_ddC hw he ha

end

section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T3Space X] [CompactSpace X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

example (hs : IsKahlerRicciShrinker w f a) :
    firstChernClass w hs.positive = (a / (2 * Real.pi)) • classOf n X w ∧
      firstChernClass w hs.positive ∈ kahlerCone n X :=
  ⟨hs.firstChernClass_eq_smul, hs.firstChernClass_mem_kahlerCone⟩

end

example {X : Type*} [TopologicalSpace X] [T3Space X] [CompactSpace X]
    [ChartedSpace (Fin 0 → ℂ) X] [IsManifold 𝓘(ℂ, Fin 0 → ℂ) ω X]
    {w : ↥(closedForms 0 X)} {f : C^∞⟮𝓘(ℝ, Fin 0 → ℂ), X; ℝ⟯} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a) :
    firstChernClass w hs.positive ∈ kahlerCone 0 X :=
  hs.firstChernClass_mem_kahlerCone

assert_no_sorry firstChernClass_eq_smul_of_ricciForm_add_ddC
assert_no_sorry firstChernClass_mem_kahlerCone_of_ricciForm_add_ddC
assert_no_sorry IsKahlerRicciShrinker.firstChernClass_eq_smul
assert_no_sorry IsKahlerRicciShrinker.firstChernClass_mem_kahlerCone
