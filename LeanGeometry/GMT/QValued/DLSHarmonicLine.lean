module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FunProp

/-! # Harmonic functions on a real interval

Analytic ingredient for the interval version of De Lellis–Spadaro,
*Q-valued functions revisited*, arXiv:0803.0060v4, Lemma 3.23 (pp. 49–50).
On a real interval a vanishing Laplacian makes the derivative constant.
The interior formula determines the two endpoint limits without assuming
continuity there. For a continuous representative these are its trace values.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open InnerProductSpace Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a b : ℝ}

/-- Affine interpolation is harmonic on the open interval. -/
theorem harmonic_lineMap [FiniteDimensional ℝ E] (hab : a < b) (P R : E) :
    HarmonicOnNhd (fun t : ℝ => AffineMap.lineMap P R ((t-a)/(b-a))) (Ioo a b) := by
  let g (t : ℝ) := AffineMap.lineMap P R ((t-a)/(b-a))
  have hc : ContDiff ℝ 2 g := by
    have hq : ContDiff ℝ 2 (fun t : ℝ => (t-a)/(b-a)) :=
      (contDiff_id.sub contDiff_const).div contDiff_const (fun _ => (sub_pos.mpr hab).ne')
    simp only [g, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    exact (hq.smul contDiff_const).add contDiff_const
  have hd : deriv g = fun _ => (1 / (b-a)) • (R-P) := by
    funext t
    exact (((((hasDerivAt_id' t).sub_const a).div_const (b-a)).smul_const (R-P)).add_const P).deriv
  intro t _
  refine ⟨hc.contDiffAt, Filter.Eventually.of_forall fun s => ?_⟩
  rw [laplacian_eq_iteratedDeriv_real, show (2 : ℕ) = 1+1 from rfl, iteratedDeriv_succ,
    iteratedDeriv_one, hd, deriv_const]
  rfl

/-- An interior harmonic function admits an affine extension. No endpoint
values of the given function enter into the statement. -/
theorem exists_lineMap_of_harmonic [FiniteDimensional ℝ E] (hab : a < b) {ζ : ℝ → E}
    (hh : HarmonicOnNhd ζ (Ioo a b)) :
    ∃ P R : E, ∀ t ∈ Ioo a b, ζ t = AffineMap.lineMap P R ((t-a)/(b-a)) := by
  have hzero : (Ioo a b).EqOn (deriv (deriv ζ)) 0 := by
    intro t ht
    have hz := (hh t ht).2.eq_of_nhds
    rw [laplacian_eq_iteratedDeriv_real, show (2 : ℕ) = 1+1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one] at hz
    exact hz
  have hd : ContDiffOn ℝ 1 (deriv ζ) (Ioo a b) :=
    hh.contDiffOn.deriv_of_isOpen isOpen_Ioo (by norm_num)
  obtain ⟨v,hv⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (hd.differentiableOn one_ne_zero) hzero
  have hderiv : (Ioo a b).EqOn (deriv ζ) (deriv fun t : ℝ => t • v) := by
    intro t ht
    rw [hv t ht]
    simpa using ((hasDerivAt_id' t).smul_const v).deriv.symm
  obtain ⟨c,he⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq isPreconnected_Ioo
    (hh.contDiffOn.differentiableOn (by norm_num)) (by fun_prop) hderiv
  refine ⟨a • v + c, b • v + c, ?_⟩
  intro t ht
  rw [he ht, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_add_right_eq_sub,
    ← sub_smul, smul_smul, div_mul_cancel₀ _ (sub_pos.mpr hab).ne', sub_smul,
    ← add_assoc, sub_add_cancel]

/-- Continuity on the closed interval identifies both endpoints of the
affine extension with the prescribed values. -/
theorem eq_lineMap_of_harmonic [FiniteDimensional ℝ E] (hab : a < b) {ζ : ℝ → E}
    (hc : ContinuousOn ζ (Icc a b)) (hh : HarmonicOnNhd ζ (Ioo a b)) :
    ∀ t ∈ Icc a b, ζ t = AffineMap.lineMap (ζ a) (ζ b) ((t-a)/(b-a)) := by
  obtain ⟨P,R,h⟩ := exists_lineMap_of_harmonic hab hh
  let g (t : ℝ) := AffineMap.lineMap P R ((t-a)/(b-a))
  have hg : ContinuousOn g (Icc a b) := by
    simp only [g, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    fun_prop (disch := exact (sub_pos.mpr hab).ne')
  have he : EqOn ζ g (Ioo a b) := fun t ht => h t ht
  have he' : EqOn ζ g (Icc a b) := he.of_subset_closure hc hg Ioo_subset_Icc_self
    (by rw [closure_Ioo hab.ne])
  have ha : ζ a = P := by simpa [g] using he' (left_mem_Icc.mpr hab.le)
  have hb : ζ b = R := by
    simpa [g, div_self (sub_pos.mpr hab).ne'] using he' (right_mem_Icc.mpr hab.le)
  intro t ht
  rw [ha,hb]
  exact he' ht

end LeanGeometry.QValued
