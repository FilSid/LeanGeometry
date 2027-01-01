module

public import LeanGeometry.Ilmanen1995.BranchFiniteGrowth
public import TauCeti.Analysis.Calculus.Taylor.Integral
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Positivity

/-! # First nonzero Taylor term of a conformal shrinker at an isolated fibre -/

namespace LeanGeometry.Ilmanen1995

open Asymptotics Filter InnerProductSpace Laplacian Set Topology
open scoped ContDiff InnerProductSpace

section Taylor

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℂ → F}

/-- The full homogeneous term in the real Taylor expansion, evaluated on
the diagonal. -/
@[expose] public noncomputable def originTerm (G : ℂ → F) (n : ℕ) (z : ℂ) : F :=
  (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n G 0 (fun _ ↦ z)

/-- Vanishing of the earlier homogeneous terms and nonvanishing of the
degree-n term, as a polynomial, without postulating its shape. -/
@[expose] public def HasFirstTerm (G : ℂ → F) (n : ℕ) : Prop :=
  (∀ k < n, ∀ z, originTerm G k z = 0) ∧ ∃ z, originTerm G n z ≠ 0

private theorem taylor_bound (hG : ContDiffAt ℝ ∞ G 0) (n : ℕ) :
    (fun z ↦ G z - ∑ k ∈ Finset.range (n + 1), originTerm G k z) =O[𝓝 0]
      (fun z ↦ ‖z‖ ^ (n + 1)) := by
  simpa only [sub_zero, originTerm] using
    (hG.of_le (by simp : (n : WithTop ℕ∞) + 1 ≤ ∞)).isBigO_sub_sum_iteratedFDeriv (n := n)

/-- A power lower bound on a sequence detects a nonzero Taylor jet. -/
public theorem exists_first_term_of_frequent_power_lt (hG : ContDiffAt ℝ ∞ G 0) (h0 : G 0 = 0)
    (h : ∃ n : ℕ, ∃ᶠ z in 𝓝[≠] (0 : ℂ), ‖z‖ ^ n < ‖G z‖) :
    ∃ n : ℕ, HasFirstTerm G (n + 1) := by
  classical
  obtain ⟨n,hn⟩ := h
  have hex : ∃ k : ℕ, ∃ z, originTerm G k z ≠ 0 := by
    by_contra! hz
    have hb : G =O[𝓝 0] (fun z ↦ ‖z‖ ^ (n + 1)) := by simpa [hz] using taylor_bound hG n
    have ho : G =o[𝓝 0] (fun z ↦ ‖z‖ ^ n) :=
      hb.trans_isLittleO (isLittleO_norm_pow_norm_pow n.lt_succ_self)
    obtain ⟨z,hz',hle⟩ := (hn.and_eventually
      ((ho.def zero_lt_one).filter_mono nhdsWithin_le_nhds)).exists
    exact hz'.not_ge (by simpa using hle)
  let k := Nat.find hex
  have hk : HasFirstTerm G k := by
    refine ⟨fun j hj z ↦ ?_, Nat.find_spec hex⟩
    exact by_contra fun hz ↦ hj.not_ge (Nat.find_min' hex ⟨z,hz⟩)
  generalize k = m at hk
  cases m with
  | zero =>
    obtain ⟨z,hz⟩ := hk.2
    exact (hz (by simp [originTerm, iteratedFDeriv_zero_apply, h0])).elim
  | succ k => exact ⟨k,hk⟩

/-- Uniform remainder estimate after the first homogeneous term. -/
public theorem HasFirstTerm.taylor_remainder {n : ℕ} (h : HasFirstTerm G n)
    (hG : ContDiffAt ℝ ∞ G 0) : (fun z ↦ G z - originTerm G n z) =O[𝓝 0]
      (fun z ↦ ‖z‖ ^ (n + 1)) := by
  refine (taylor_bound hG n).congr_left fun z ↦ ?_
  rw [Finset.sum_range_succ, Finset.sum_eq_zero
    (fun k hk ↦ h.1 k (Finset.mem_range.mp hk) z), zero_add]

end Taylor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The denominator-free conformal shrinker equation rules out infinite-order
branching at an isolated point of a fibre. -/
public theorem exists_first_term_of_conformal_shrinker {F : ℂ → E}
    (hf : ContDiffAt ℝ ∞ F 0)
    (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), F z ≠ F 0 ∧
      ‖fderiv ℝ F z 1‖ = ‖fderiv ℝ F z Complex.I‖ ∧
      ⟪fderiv ℝ F z 1, fderiv ℝ F z Complex.I⟫_ℝ = 0 ∧
      Δ F z + (1 / 2 : ℝ) •
        (‖fderiv ℝ F z 1‖ ^ 2 • F z -
          ⟪F z, fderiv ℝ F z 1⟫_ℝ • fderiv ℝ F z 1 -
          ⟪F z, fderiv ℝ F z Complex.I⟫_ℝ • fderiv ℝ F z Complex.I) = 0) :
    ∃ n : ℕ, HasFirstTerm (fun z ↦ F z - F 0) (n + 1) := by
  let G (z) := F z - F 0
  have hg : ContDiffAt ℝ ∞ G 0 := hf.sub contDiffAt_const
  have h0 : G 0 = 0 := sub_self _
  refine exists_first_term_of_frequent_power_lt hg h0
    (exists_frequent_power_lt_of_conformal (B := (‖F 0‖ + 1) / 2)
      (by positivity) hg.continuousAt h0 ?_)
  have hn := hf.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖F 0‖))
  have hs := (hf.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  filter_upwards [h, hn.filter_mono nhdsWithin_le_nhds,
    hs.filter_mono nhdsWithin_le_nhds] with z hz hb hF
  obtain ⟨hne,h1,h2,h3⟩ := hz
  have he : Δ F z = shrinkerRHS F z := by
    rw [eq_neg_of_add_eq_zero_left h3, shrinkerRHS, neg_smul]
  have hd : fderiv ℝ G z = fderiv ℝ F z :=
    ((hF.differentiableAt two_ne_zero).hasFDerivAt.sub_const (F 0)).fderiv
  have hΔ : Δ G z = Δ F z := by
    change Δ (F - (fun _ : ℂ ↦ F 0)) z = _
    rw [hF.laplacian_sub contDiffAt_const, laplacian_const, Pi.zero_apply, sub_zero]
  rw [hd,hΔ,he]
  exact ⟨sub_ne_zero.mpr hne, hF.sub contDiffAt_const, h1, h2,
    (norm_shrinkerRHS_le_of_conformal h1 h2).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_of_lt hb) two_pos.le) (sq_nonneg _))⟩

end LeanGeometry.Ilmanen1995
