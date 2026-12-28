module

public import LeanGeometry.Geometry.Kahler.VolumeRicci
import LeanGeometry.Geometry.Complex.ChartMaximum
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Penalizing a strictly plurisubharmonic function

A holomorphic map into a smaller-dimensional space has a nonzero
kernel direction. Every smooth penalty pulled back by this map has
zero Levi form in that direction, even at a critical point of the map.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex
open scoped ContDiff ComplexOrder MatrixOrder

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => (Fin n → ℂ)

private theorem injective_of_levi_max {L : V → ι → ℂ} {P : V → ℝ} {z : V}
    (hL : ContDiffAt ℂ 2 L z) (hP : ContDiffAt ℝ 2 P z)
    (hp : ∀ v : V, v ≠ 0 → 0 < localDDC P z ![v, I • v])
    {Q : (ι → ℂ) → ℝ} (hQ : ContDiffAt ℝ 2 Q (L z))
    (hm : IsLocalMax (P - Q ∘ L) z) :
    Function.Injective (fderiv ℂ L z).toLinearMap := by
  let F := P - Q ∘ L
  have hc := hQ.comp z (hL.restrict_scalars ℝ)
  have hF : ContDiffAt ℝ 2 F z := hP.sub hc
  have h : leviMatrix (fderiv ℝ (fderiv ℝ F) z) ≤ 0 :=
    chartHessian_nonpos (ι := Fin n) (f := F) (x := z) hF hm
  refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
  change fderiv ℂ L z v = 0 at hv
  have hz : localDDC (Q ∘ L) z ![v, I • v] = 0 := by
    rw [localDDC, extDeriv_dC_comp_complex hQ hL, hv]
    exact ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) rfl
  have hq := (Matrix.nonneg_iff_posSemidef.mp (neg_nonneg.mpr h)).dotProduct_mulVec_nonneg v
  rw [Matrix.neg_mulVec, dotProduct_neg, neg_nonneg, Complex.nonpos_iff] at hq
  have hn : localDDC F z ![v, I • v] ≤ 0 := by
    rw [localDDC, extDeriv_dC_apply_I hF]
    exact mul_nonpos_of_nonneg_of_nonpos zero_le_two hq.1
  rw [localDDC_sub hP hc, ContinuousAlternatingMap.sub_apply, hz, sub_zero] at hn
  by_contra hv'
  exact (hp v hv').not_ge hn

/-- A quadratic penalty in fewer than n holomorphic coordinates cannot
produce a local maximum of a strictly plurisubharmonic function.
The coefficient may have either sign. -/
theorem not_isLocalMax_of_levi_penalty {L : V → ι → ℂ} {P : V → ℝ} {z : V}
    (hn : Fintype.card ι < n) (hL : ContDiffAt ℂ 2 L z) (hP : ContDiffAt ℝ 2 P z)
    (hp : ∀ v : V, v ≠ 0 → 0 < localDDC P z ![v, I • v]) (A : ℝ) (b : ι → ℂ) :
    ¬IsLocalMax (fun y ↦ P y - A * ∑ i, ‖L y i - b i‖ ^ 2) z := by
  intro hm
  let Q := fun u : ι → ℂ ↦ A * ∑ i, ‖u i - b i‖ ^ 2
  have hQ : ContDiffAt ℝ 2 Q (L z) := contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦
    ((contDiffAt_pi.mp (contDiffAt_id (𝕜 := ℝ) (x := L z)) i).sub contDiffAt_const).norm_sq ℂ)
  have hi := injective_of_levi_max hL hP hp hQ hm
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  simp only [Module.finrank_pi, Fintype.card_fin] at hle
  exact hn.not_ge hle

end LeanGeometry.Kahler
