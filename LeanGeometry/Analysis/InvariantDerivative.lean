module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! # The derivative of an invariant map on the kernel of the stabilizer sum -/

public section
namespace LeanGeometry

/-- Each element of the stabilizer leaves the derivative unchanged. Thus
the derivative vanishes on every vector whose stabilizer sum is zero. -/
theorem fderiv_eq_zero_of_stabilizer_sum_eq_zero {H E Y : Type*} [Group H]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (ρ : ContRepresentation ℂ H E) {F : E → Y} {x v : E} (hF : DifferentiableAt ℂ F x)
    (hi : ∀ g z, F (ρ g z) = F z) (S : Finset H) (hS : ∀ g, g ∈ S ↔ ρ g x = x)
    (hv : ∑ g ∈ S, ρ g v = 0) :
    fderiv ℂ F x v = 0 := by
  have hone : (1 : H) ∈ S := (hS 1).mpr (by rw [map_one]; rfl)
  have hd (g : H) (hg : g ∈ S) : fderiv ℂ F x (ρ g v) = fderiv ℂ F x v := by
    have hfix := (hS g).mp hg
    have hFg : DifferentiableAt ℂ F (ρ g x) := by rwa [hfix]
    have he : F ∘ ρ g = F := funext (hi g)
    have hc := (hFg.hasFDerivAt.comp x (ρ g).hasFDerivAt).fderiv
    rw [he, hfix] at hc
    exact congrArg (fun L : E →L[ℂ] Y ↦ L v) hc.symm
  have hz : (S.card : ℂ) • fderiv ℂ F x v = 0 := by
    rw [Nat.cast_smul_eq_nsmul, ← Finset.sum_const]
    refine (Finset.sum_congr rfl fun g hg ↦ (hd g hg).symm).trans ?_
    rw [← map_sum, hv, map_zero]
  exact (smul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr
    (Finset.card_pos.mpr ⟨1, hone⟩).ne')

end LeanGeometry
