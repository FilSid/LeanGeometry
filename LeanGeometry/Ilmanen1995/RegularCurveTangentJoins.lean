module

public import LeanGeometry.Ilmanen1995.Fenchel
public import Mathlib.Analysis.Calculus.TangentCone.DimOne
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! # Matching one-sided tangents of an immersed regular level -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set

/-- A continuous injective real phase on an interval has the same sign
on both nonzero one-sided derivatives at an interior subdivision point. -/
public theorem same_sign_of_injective_phase_oneSided_derivatives
    {f : ℝ → ℝ} {a x b l r : ℝ} (hax : a < x) (hxb : x < b)
    (hC : ContinuousOn f (Icc a b)) (hI : InjOn f (Icc a b))
    (hL : HasDerivWithinAt f l (Icc a x) x) (hR : HasDerivWithinAt f r (Icc x b) x)
    (hl : l ≠ 0) (hr : r ≠ 0) : (0 < l ∧ 0 < r) ∨ (l < 0 ∧ r < 0) := by
  have hAL := (uniqueDiffOn_Icc hax x (right_mem_Icc.mpr hax.le)).accPt
  have hAR := (uniqueDiffOn_Icc hxb x (left_mem_Icc.mpr hxb.le)).accPt
  have hSL : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hxb.le
  have hSR : Icc x b ⊆ Icc a b := Icc_subset_Icc_left hax.le
  rcases hC.strictMonoOn_of_injOn_Icc' (hax.trans hxb).le hI with hm | ha
  · exact Or.inl ⟨lt_of_le_of_ne (hL.nonneg_of_monotoneOn hAL (hm.monotoneOn.mono hSL)) hl.symm,
      lt_of_le_of_ne (hR.nonneg_of_monotoneOn hAR (hm.monotoneOn.mono hSR)) hr.symm⟩
  · exact Or.inr ⟨lt_of_le_of_ne (hL.nonpos_of_antitoneOn hAL (ha.antitoneOn.mono hSL)) hl,
      lt_of_le_of_ne (hR.nonpos_of_antitoneOn hAR (ha.antitoneOn.mono hSR)) hr⟩

/-- A once-around periodic trace is locally injective across its terminal
seam as well as at interior positive parameters. The proof uses the
actual representative in the initial half-open period. -/
public theorem injOn_Icc_of_periodic_of_injOn_Ioc {L : Type*} {β : ℝ → L}
    {p x δ : ℝ} (hx : 0 < x) (hxp : x ≤ p) (hsmall : δ < x / 2)
    (hPeriod : Periodic β p) (hInj : InjOn β (Ioc 0 p)) :
    InjOn β (Icc (x-δ) (x+δ)) := by
  let q (t : ℝ) := if t ≤ p then t else t-p
  have hQ (t : ℝ) (ht : t ∈ Icc (x-δ) (x+δ)) : q t ∈ Ioc 0 p := by
    by_cases h : t ≤ p
    · simp only [q,ite_eq_left h]
      exact ⟨by linarith [ht.1], h⟩
    · simp only [q,ite_eq_right h]
      exact ⟨sub_pos.mpr (lt_of_not_ge h),by linarith [ht.2]⟩
  have hRead (t : ℝ) : β (q t) = β t := by
    by_cases h : t ≤ p
    · simp only [q,ite_eq_left h]
    · simp only [q,ite_eq_right h]
      exact (by simpa only [sub_add_cancel] using hPeriod (t-p) : β t = β (t-p)).symm
  intro s hs t ht he
  have hq := hInj (hQ s hs) (hQ t ht) ((hRead s).trans (he.trans (hRead t).symm))
  by_cases hS : s ≤ p <;> by_cases hT : t ≤ p
  · simpa only [q,ite_eq_left hS,ite_eq_left hT] using hq
  · simp only [q,ite_eq_left hS,ite_eq_right hT] at hq
    linarith [hs.1,ht.2]
  · simp only [q,ite_eq_right hS,ite_eq_left hT] at hq
    linarith [hs.2,ht.1]
  · simp only [q,ite_eq_right hS,ite_eq_right hT] at hq
    linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A regular immersed local curve evaluated on a continuous injective
real phase has matching one-sided unit tangents. The one-sided ambient
velocities may have different magnitudes. -/
public theorem normalized_tangent_eq_of_injective_phase_oneSided_derivatives
    {f : ℝ → ℝ} {g : ℝ → E} {a x b l r : ℝ} {v : E} (hax : a < x) (hxb : x < b)
    (hC : ContinuousOn f (Icc a b)) (hI : InjOn f (Icc a b))
    (hL : HasDerivWithinAt f l (Icc a x) x) (hR : HasDerivWithinAt f r (Icc x b) x)
    (hl : l ≠ 0) (hr : r ≠ 0) (hG : HasDerivAt g v (f x)) :
    HasDerivWithinAt (g ∘ f) (l • v) (Icc a x) x ∧
      HasDerivWithinAt (g ∘ f) (r • v) (Icc x b) x ∧
      NormedSpace.normalize (l • v) = NormedSpace.normalize (r • v) := by
  refine ⟨hG.scomp_hasDerivWithinAt x hL,hG.scomp_hasDerivWithinAt x hR,?_⟩
  have hp : 0 < l / r := by
    rcases same_sign_of_injective_phase_oneSided_derivatives hax hxb hC hI hL hR hl hr with h | h
    · exact div_pos h.1 h.2
    · exact div_pos_of_neg_of_neg h.1 h.2
  rw [show l • v = (l/r) • (r • v) by rw [smul_smul,div_mul_cancel₀ _ hr],
    NormedSpace.normalize_smul_of_pos hp]

end LeanGeometry.Ilmanen1995
