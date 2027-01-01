module

public import LeanGeometry.Geometry.Complex.ShiftedOrbitMoments
public import LeanGeometry.Analysis.HolomorphicLeftInverse
import LeanGeometry.Geometry.Complex.OrbitSeparator
import LeanGeometry.Analysis.SquaredWeightDerivative
import LeanGeometry.Analysis.OrbitSumDerivative
import LeanGeometry.Analysis.InvariantDerivative
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! # Differential of the finite orbit map -/

public section
namespace LeanGeometry

open Filter Topology
open scoped ContDiff

variable {H : Type*} [Group H] [Fintype H] [DecidableEq H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ))

local notation "E" => (Fin n → ℂ)
local notation "Y" => ((H ⊕ H → Option (Fin n)) → ℂ)

/-- The kernel of the differential of the finite orbit map is precisely
the kernel of averaging over the stabilizer of the point. -/
theorem fderiv_orbitMoments_eq_zero_iff (x v : E) (S : Finset H)
    (hS : ∀ g, g ∈ S ↔ ρ g x = x) :
    fderiv ℂ (orbitMoments ρ) x v = 0 ↔ ∑ g ∈ S, ρ g v = 0 := by
  have hd := (contDiff_orbitMoments ρ).differentiable (by simp) x
  refine ⟨fun hv ↦ ?_, fderiv_eq_zero_of_stabilizer_sum_eq_zero ρ hd
    (fun g z ↦ ((orbitMoments_eq_iff ρ z _).mpr ⟨g, rfl⟩).symm) S hS⟩
  obtain ⟨P, hP, hx, hz, hp⟩ := exists_orbit_separator_sq_mul_coord ρ x
  have hdp := hP.differentiable (by simp)
  funext j
  obtain ⟨a, b, ha⟩ := hp j
  obtain ⟨L, hL⟩ := exists_clm_orbitMoments_eq_sum_prod_sub ρ a b
  let F := fun (g : H) (z : E) ↦ P (ρ g z) ^ 2 * (ρ g z j - x j)
  have he : (fun z ↦ ∑ g : H, F g z) = L ∘ orbitMoments ρ := by
    funext z
    rw [Function.comp_apply, hL]
    exact Finset.sum_congr rfl fun g _ ↦ ha (ρ g z)
  have hF (g : H) : DifferentiableAt ℂ (F g) x := by
    have hq := (hdp (ρ g x)).comp_continuousLinearMap (ρ g) x
    have hj : DifferentiableAt ℂ (fun z ↦ ρ g z j) x :=
      ((ContinuousLinearMap.proj j).comp (ρ g)).differentiableAt
    exact (hq.pow 2).mul (hj.sub_const (x j))
  have hm := fderiv_sum_eq_mul_sum_apply ρ F S (P x ^ 2) j x v hF
    (fun g hg ↦ fderiv_sq_mul_coord_sub_of_fixed (ρ g) P x v j (hdp _) ((hS g).mp hg))
    (fun g hg ↦ fderiv_sq_mul_coord_sub_of_zero (ρ g) P x v j (hdp _)
      (hz g (mt (hS g).mpr hg)))
  rw [he, fderiv_comp x L.differentiableAt hd, ContinuousLinearMap.comp_apply, hv, map_zero] at hm
  exact (mul_eq_zero.mp hm.symm).resolve_left (pow_ne_zero _ hx)

/-- No nonzero vector fixed by the stabilizer is in this kernel. -/
theorem eq_zero_of_fderiv_orbitMoments_eq_zero_of_fixed {x v : E}
    (hf : ∀ g : H, ρ g x = x → ρ g v = v)
    (hv : fderiv ℂ (orbitMoments ρ) x v = 0) : v = 0 := by
  classical
  let S := Finset.univ.filter fun g : H ↦ ρ g x = x
  have hs (g : H) : g ∈ S ↔ ρ g x = x := by simp [S]
  have hone : (1 : H) ∈ S := (hs 1).mpr (by rw [map_one]; rfl)
  have he : (S.card : ℂ) • v = 0 := by
    rw [Nat.cast_smul_eq_nsmul, ← Finset.sum_const]
    refine (Finset.sum_congr rfl fun g hg ↦ (hf g ((hs g).mp hg)).symm).trans ?_
    exact (fderiv_orbitMoments_eq_zero_iff ρ x v S hs).mp hv
  exact (smul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr
    (Finset.card_pos.mpr ⟨1, hone⟩).ne')

/-- Restriction to a subspace fixed by the stabilizer gives an immersion
at the given point, with a holomorphic local left inverse. -/
theorem exists_leftInverse_orbitMoments_subtype (D : Submodule ℂ E) (x : D)
    (hf : ∀ v ∈ D, ∀ g : H, ρ g x = x → ρ g v = v) :
    Function.Injective (fderiv ℂ (orbitMoments ρ ∘ D.subtypeL) x) ∧
      ∃ G : Y → D, ContDiffAt ℂ ω G (orbitMoments ρ x) ∧
        ∀ᶠ z : D in 𝓝 x, G (orbitMoments ρ z.val) = z := by
  have h := (contDiff_orbitMoments ρ).comp D.subtypeL.contDiff
  suffices hi : Function.Injective (fderiv ℂ (orbitMoments ρ ∘ D.subtypeL) x) from
    ⟨hi, exists_contDiffAt_leftInverse_of_injective_fderiv h.contDiffAt hi⟩
  intro v w he
  rw [← sub_eq_zero, ← map_sub] at he
  rw [fderiv_comp x ((contDiff_orbitMoments ρ).differentiable (by simp) _)
    D.subtypeL.differentiableAt, ContinuousLinearMap.comp_apply, D.subtypeL.fderiv] at he
  apply sub_eq_zero.mp
  exact Subtype.ext (eq_zero_of_fderiv_orbitMoments_eq_zero_of_fixed ρ
    (hf _ (v - w).property) he)

end LeanGeometry
