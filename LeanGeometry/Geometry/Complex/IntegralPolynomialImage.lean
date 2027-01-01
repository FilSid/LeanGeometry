module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Images of integral polynomial maps over the complex numbers -/

namespace LeanGeometry

open MvPolynomial

variable {I J : Type*} [Finite I]

/-- For an integral substitution, every common zero of the relations among
the coordinate polynomials is attained. Only the source needs finitely many variables. -/
public theorem range_aeval_eq_zeroLocus_ker_of_isIntegral (P : J → MvPolynomial I ℂ)
    (hi : (aeval (R := ℂ) P).toRingHom.IsIntegral) :
    Set.range (fun x : I → ℂ ↦ fun j ↦ aeval x (P j)) =
      zeroLocus ℂ (RingHom.ker (aeval (R := ℂ) P)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩ p hp
    rw [← comp_aeval_apply P (aeval (R := ℂ) x), RingHom.mem_ker.mp hp, map_zero]
  · intro y hy
    let φ := (aeval (R := ℂ) P).toRingHom
    have hk : RingHom.ker φ ≤ vanishingIdeal ℂ {y} :=
      fun p hp ↦ (mem_vanishingIdeal_singleton_iff y p).mpr (hy p hp)
    have hn : (vanishingIdeal ℂ {y}).map φ ≠ ⊤ :=
      (Ideal.map_eq_top_iff_of_ker_le φ hk hi).not.mpr (Ideal.IsMaximal.ne_top inferInstance)
    obtain ⟨M, hm, hle⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨x, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hm
    refine ⟨x, funext fun j ↦ ?_⟩
    have hj : X j - C (y j) ∈ vanishingIdeal ℂ {y} := by
      rw [mem_vanishingIdeal_singleton_iff]
      simp
    have he : aeval x (aeval P (X j - C (y j))) = 0 :=
      (mem_vanishingIdeal_singleton_iff x _).mp (hle (Ideal.mem_map_of_mem φ hj))
    rw [comp_aeval_apply] at he
    simpa [aeval_C, sub_eq_zero] using he

end LeanGeometry
