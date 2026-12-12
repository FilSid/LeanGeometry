module

public import LeanGeometry.GMT.QValued.IntrinsicEnergy
public import LeanGeometry.GMT.QValued.DLSErrataWeakLimit
import Mathlib.Tactic.Linarith

/-! # Intrinsic energy and the Hilbert norm of coordinate majorants

DLS Definitions 0.5–0.6 and the lower semicontinuity step in §2.3.2.
The same majorant in each direction controls all scalar distance probes.
We pass to weak limits of these finitely many majorants before choosing a
test configuration. The energy contains no factor of one half.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

variable {m Q : ℕ} {E : Type*} [NormedAddCommGroup E]
  {Ω : Set (Source m)} {f : Source m → Sym E Q}

/-- The square integral of the pointwise Euclidean norm, computed on L² classes. -/
theorem dls_integral_sum_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} [Fintype ι] (B : ι → Lp ℝ 2 μ) :
    (∫ x, ∑ j, (B j x)^2 ∂μ) = ∑ j, ‖B j‖^2 := by
  rw [integral_finsetSum _ (fun j _ => (Lp.memLp (B j)).integrable_sq)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, sq]

/-- Choose L² representatives of the least partial derivative bounds. -/
theorem HasDirichletEnergy.lp_bounds {d : ℝ} (h : HasDirichletEnergy Ω f d) :
    ∃ B : Fin m → Lp ℝ 2 (volume.restrict Ω),
      IsSobolevBound Ω 2 f (fun j x => B j x) ∧ d = ∑ j, ‖B j‖^2 := by
  obtain ⟨_,b,⟨hb,_⟩,rfl⟩ := h
  let B (j : Fin m) := (hb.1 j).1.toLp (b j)
  have he (j : Fin m) : (B j : Source m → ℝ) =ᵐ[volume.restrict Ω] b j :=
    (hb.1 j).1.coeFn_toLp
  refine ⟨B,⟨?_,?_⟩,?_⟩
  · intro j
    refine ⟨Lp.memLp _,?_⟩
    filter_upwards [he j,(hb.1 j).2] with x hx hn using hn.trans_eq hx.symm
  · intro T
    refine ⟨(hb.2 T).1, fun j => ?_⟩
    obtain ⟨g,hg,hd,hc⟩ := (hb.2 T).2 j
    refine ⟨g,hg,hd,?_⟩
    filter_upwards [he j,hc] with x hx hn using hn.trans_eq hx.symm
  · rw [← dls_integral_sum_sq B]
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr he] with x hx
    exact Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (hx j).symm

/-- Any common tuple of admissible L² bounds dominates the intrinsic energy. -/
theorem HasDirichletEnergy.le_lp_bounds {d : ℝ} (h : HasDirichletEnergy Ω f d)
    (B : Fin m → Lp ℝ 2 (volume.restrict Ω))
    (hB : IsSobolevBound Ω 2 f (fun j x => B j x)) : d ≤ ∑ j, ‖B j‖^2 := by
  obtain ⟨_,b,hb,rfl⟩ := h
  rw [← dls_integral_sum_sq B, integral_finsetSum _ (fun j _ => (hb.1.1 j).1.integrable_sq),
    integral_finsetSum _ (fun j _ => (Lp.memLp (B j)).integrable_sq)]
  refine Finset.sum_le_sum fun j _ =>
    integral_mono_ae (hb.1.1 j).1.integrable_sq (Lp.memLp (B j)).integrable_sq ?_
  filter_upwards [(hb.1.1 j).2, hb.2 _ hB j] with x hn hx using pow_le_pow_left₀ hn hx 2

/-- The Hilbert lower bound for finitely many simultaneous weak limits.
The upper energy sequence need only converge along the chosen subsequence. -/
theorem dls_weak_sum_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} [Fintype ι] {B : ℕ → ι → H} {b : ι → H} {d : ℕ → ℝ} {D : ℝ}
    (hw : ∀ j, Tendsto (fun n => toWeakSpace ℝ _ (B n j)) atTop (𝓝 (toWeakSpace ℝ _ (b j))))
    (he : ∀ n, (∑ j, ‖B n j‖^2) ≤ d n) (hd : Tendsto d atTop (𝓝 D)) :
    (∑ j, ‖b j‖^2) ≤ D := by
  let L (j : ι) (n : ℕ) := 2 * ⟪b j, B n j⟫ - ‖b j‖^2
  have hl (j : ι) : Tendsto (L j) atTop (𝓝 (‖b j‖^2)) := by
    have ht : Tendsto (fun n => ⟪b j, B n j⟫) atTop (𝓝 ⟪b j, b j⟫) :=
      ((WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ (b j))).tendsto _).comp (hw j)
    have hh := (ht.const_mul 2).sub_const (‖b j‖^2)
    rw [real_inner_self_eq_norm_sq, two_mul, add_sub_cancel_right] at hh
    exact hh
  apply le_of_tendsto_of_tendsto (tendsto_finsetSum Finset.univ (fun j _ => hl j)) hd
  filter_upwards with n
  apply le_trans _ (he n)
  apply Finset.sum_le_sum
  intro j _
  have hn := sq_nonneg ‖b j - B n j‖
  rw [norm_sub_sq_real] at hn
  dsimp [L]
  linarith

end LeanGeometry.QValued
