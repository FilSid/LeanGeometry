module

public import LeanGeometry.Ilmanen1995.FiniteBranchJet
import TauCeti.Analysis.Calculus.IteratedFDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Differentiating the first nonzero homogeneous Taylor term -/

namespace LeanGeometry.Ilmanen1995

open Asymptotics Filter Function Set Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℂ → E}

/-- Scaling the diagonal Taylor term. -/
public theorem originTerm_smul (G : ℂ → E) (n : ℕ) (t : ℝ) (z : ℂ) :
    originTerm G n (t • z) = (t ^ n) • originTerm G n z := by
  unfold originTerm
  rw [(iteratedFDeriv ℝ n G 0).map_smul_univ (fun _ ↦ t) (fun _ ↦ z)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact smul_comm _ _ _

/-- Real differentiability of the degree-(n+1) coefficient polynomial,
with derivative the degree-n coefficient of the differential. -/
public theorem hasFDerivAt_originTerm (hG : ContDiffAt ℝ ∞ G 0) (n : ℕ) (z : ℂ) :
    HasFDerivAt (originTerm G (n + 1)) (originTerm (fderiv ℝ G) n z) z := by
  let L := iteratedFDeriv ℝ (n + 1) G 0
  have h := HasFDerivAt.multilinear_comp L (g := fun _ ↦ id) (fun _ ↦ hasFDerivAt_id z)
  refine (h.const_smul (((n + 1).factorial : ℝ)⁻¹)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  have hℓ (i : Fin (n + 1)) : L (update (fun _ ↦ z) i v) =
      iteratedFDeriv ℝ n (fderiv ℝ G) 0 (fun _ ↦ z) v := by
    let V : Fin (n + 1) → ℂ := update (fun _ ↦ z) (Fin.last n) v
    have he : update (fun _ ↦ z) i v = V ∘ Equiv.swap i (Fin.last n) := by
      ext j
      simp only [V, comp_apply, update_apply, Equiv.swap_apply_def]
      split_ifs <;> grind
    unfold L
    rw [he, hG.iteratedFDeriv_comp_perm_of_minSmoothness_le (by simp),
      iteratedFDeriv_succ_apply_right]
    unfold V
    rw [Fin.init_update_last, update_self]
    rfl
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, id_eq, ContinuousMultilinearMap.toContinuousLinearMap_apply, hℓ,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, originTerm, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_add, Nat.cast_one]
  congr 1
  field_simp

/-- Euler's identity for this polynomial, written with the derivative coefficient. -/
public theorem originTerm_fderiv_self (G : ℂ → E) (n : ℕ) (z : ℂ) :
    originTerm (fderiv ℝ G) n z z = ((n : ℝ) + 1) • originTerm G (n + 1) z := by
  unfold originTerm
  rw [smul_apply, iteratedFDeriv_succ_apply_right, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, smul_smul]
  have he : (n + 1 : ℝ) * ((n + 1 : ℝ) * n.factorial)⁻¹ = (n.factorial : ℝ)⁻¹ := by field_simp
  rw [he]
  rfl

/-- Nonvanishing and minimality pass to the derivative with one lower degree. -/
public theorem HasFirstTerm.derivative {n : ℕ} (h : HasFirstTerm G (n + 1))
    (hG : ContDiffAt ℝ ∞ G 0) : HasFirstTerm (fderiv ℝ G) n := by
  constructor
  · intro k hk z
    have he : originTerm G (k + 1) = 0 := funext (h.1 _ (Nat.succ_lt_succ hk))
    rw [← (hasFDerivAt_originTerm hG k z).fderiv, he, fderiv_zero]
    rfl
  · obtain ⟨z,hz⟩ := h.2
    refine ⟨z,fun he ↦ ?_⟩
    have h' := originTerm_fderiv_self G n z
    rw [he, zero_apply] at h'
    exact (smul_ne_zero (by positivity : (n : ℝ) + 1 ≠ 0) hz) h'.symm

end LeanGeometry.Ilmanen1995
