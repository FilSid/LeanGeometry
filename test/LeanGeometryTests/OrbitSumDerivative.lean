module

import LeanGeometry.Analysis.OrbitSumDerivative
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import LeanGeometry.Geometry.Complex.ShiftedCoordinateProduct
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open scoped Classical

example {H : Type*} [Group H] [Fintype H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ)) (j : Fin n) (x v : Fin n → ℂ) :
    let S := Finset.univ.filter fun g : H ↦ ρ g x = x
    ∃ (a : H → Option (Fin n)) (b : H → ℂ),
      let P := fun y : Fin n → ℂ ↦ ∏ i, ((a i).elim 1 y - b i)
      P x ≠ 0 ∧
        fderiv ℂ (fun z ↦ ∑ g : H, P (ρ g z) ^ 2 * (ρ g z j - x j)) x v =
          P x ^ 2 * ((∑ g ∈ S, ρ g v) j) := by
  intro S
  obtain ⟨a, b, hx, hzero⟩ := exists_prod_shifted_coord_ne_zero x (fun g ↦ ρ g x)
  refine ⟨a, b, ?_⟩
  intro P
  let Q := fun (g : H) (z : Fin n → ℂ) ↦ P (ρ g z)
  let L := fun (g : H) (z : Fin n → ℂ) ↦ ρ g z j - x j
  have hQ (g : H) : DifferentiableAt ℂ (Q g) x := by
    refine (show ContDiff ℂ 1 (Q g) from ?_).differentiable one_ne_zero x
    dsimp only [Q, P]
    refine contDiff_prod fun i _ ↦ ?_
    cases a i with
    | none =>
      change ContDiff ℂ 1 (fun _ : Fin n → ℂ ↦ (1 : ℂ) - b i)
      exact contDiff_const
    | some k => exact (contDiff_pi.mp (ρ g).contDiff k).sub contDiff_const
  have hL (g : H) : HasFDerivAt (L g) ((ContinuousLinearMap.proj j).comp (ρ g)) x :=
    (hasFDerivAt_pi'.mp (ρ g).hasFDerivAt j).sub_const (x j)
  have hd (g : H) := ((hQ g).hasFDerivAt.mul (hQ g).hasFDerivAt).mul (hL g)
  refine ⟨hx, ?_⟩
  simp only [pow_two]
  refine fderiv_sum_eq_mul_sum_apply ρ (fun g ↦ Q g * Q g * L g) S
    (P x * P x) j x v (fun g ↦ (hd g).differentiableAt) ?_ ?_
  · intro g hg
    have he : ρ g x = x := (Finset.mem_filter.mp hg).2
    rw [(hd g).fderiv]
    simp [L, Q, he]
  · intro g hg
    have he : ρ g x ≠ x := fun h ↦ hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hv : Q g x = 0 := hzero g he
    rw [(hd g).fderiv]
    simp [hv]

assert_no_sorry fderiv_sum_eq_mul_sum_apply

end LeanGeometry
