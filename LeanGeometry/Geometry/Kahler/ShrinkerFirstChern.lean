module

public import LeanGeometry.Geometry.Kahler.RicciShrinker

/-!
# First Chern class of a compact Kähler–Ricci soliton

The soliton equation determines the first Chern class from the class of the
same Kähler form. At a positive scale this exhibits a Kähler representative
of the first Chern class.
-/

public section

open scoped ContDiff Manifold

namespace KAWA

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

/-- A Ricci equation with a global potential fixes the first Chern class at any real scale. -/
theorem firstChernClass_eq_smul_of_ricciForm_add_ddC (hw : IsKahler w)
    (he : ricciForm w hw + ddC n X f = a • w) :
    firstChernClass w hw = (a / (2 * Real.pi)) • classOf n X w := by
  have hclass : classOf n X (a • w) = classOf n X (ricciForm w hw) :=
    (class_eq_iff n X _ _).mpr ⟨f, he.symm⟩
  rw [firstChernClass, ← hclass, map_smul, smul_smul, div_eq_inv_mul]

/-- For a positive scale the first Chern class has Kähler representative
`(a / (2 * Real.pi)) • w`. -/
theorem firstChernClass_mem_kahlerCone_of_ricciForm_add_ddC (hw : IsKahler w)
    (he : ricciForm w hw + ddC n X f = a • w) (ha : 0 < a) :
    firstChernClass w hw ∈ kahlerCone n X := by
  have hscale : 0 < a / (2 * Real.pi) := div_pos ha (mul_pos two_pos Real.pi_pos)
  refine ⟨(a / (2 * Real.pi)) • w, hw.smul hscale, ?_⟩
  rw [map_smul, firstChernClass_eq_smul_of_ricciForm_add_ddC hw he]

end KAWA

namespace LeanGeometry.Kahler

open KAWA

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T3Space X] [CompactSpace X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

/-- The normalized first Chern class of a compact shrinker is a multiple
of the soliton Kähler class. -/
theorem IsKahlerRicciShrinker.firstChernClass_eq_smul (hs : IsKahlerRicciShrinker w f a) :
    firstChernClass w hs.positive = (a / (2 * Real.pi)) • classOf n X w :=
  firstChernClass_eq_smul_of_ricciForm_add_ddC hs.positive
    (hs.positive.ricci_eq ▸ hs.equation)

/-- A compact Kähler–Ricci shrinker has positive first Chern class in the
sense of membership in the Kähler cone. -/
theorem IsKahlerRicciShrinker.firstChernClass_mem_kahlerCone (hs : IsKahlerRicciShrinker w f a) :
    firstChernClass w hs.positive ∈ kahlerCone n X :=
  firstChernClass_mem_kahlerCone_of_ricciForm_add_ddC hs.positive
    (hs.positive.ricci_eq ▸ hs.equation) hs.scale_pos

end LeanGeometry.Kahler
