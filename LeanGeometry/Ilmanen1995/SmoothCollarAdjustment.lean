module

public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Smooth adjustment of a level in product collar coordinates

A cutoff translation in the height variable takes the central level to a nearby
smooth graph and matches the corresponding strict sublevels. Both maps fix the
outside of the collar. The displacement bound is independent of its derivatives
and of the base of the collar.
-/

namespace LeanGeometry.Ilmanen1995

open Set Filter Function Topology
open scoped ContDiff Manifold

/-- A compactly supported vertical translation with a small scalar parameter.
The derivative in the height variable stays strictly positive. -/
private theorem exists_collar_shift {w : ℝ} (hw : 0 < w) :
    ∃ (ε : ℝ) (L : ℝ × ℝ → ℝ), 0 < ε ∧ ContDiff ℝ ∞ L ∧
      (∀ s t, |t| ≤ w / 2 → L (s,t) = t + s) ∧
      (∀ s t, w ≤ |t| → L (s,t) = t) ∧
      ∀ s, |s| < ε → ∀ t, 0 < deriv (fun z ↦ L (s,z)) t := by
  let χ : ContDiffBump (0 : ℝ) := ⟨w / 2, w, half_pos hw, half_lt_self hw⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨C,hC⟩ := χ.hasCompactSupport.deriv.exists_bound_of_continuous
    (hχ.continuous_deriv (by simp))
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨1 / (C + 1), fun p ↦ p.2 + χ p.2 * p.1, by positivity,
    contDiff_snd.add ((hχ.comp contDiff_snd).mul contDiff_fst), ?_, ?_, ?_⟩
  · intro s t ht
    have ht' : t ∈ Metric.closedBall (0 : ℝ) χ.rIn := by
      simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, χ] using ht
    simp only [χ.one_of_mem_closedBall ht', one_mul]
  · intro s t ht
    have ht' : χ.rOut ≤ dist t 0 := by
      simpa only [dist_zero_right, Real.norm_eq_abs, χ] using ht
    simp only [χ.zero_of_le_dist ht', zero_mul, add_zero]
  · intro s hs t
    have hd := (hasDerivAt_id' t).add
      (((hχ.differentiable (by simp)) t).hasDerivAt.mul_const s)
    apply lt_of_lt_of_eq _ hd.deriv.symm
    have hlt : |deriv χ t * s| < 1 := by
      rw [abs_mul, mul_comm, ← Real.norm_eq_abs (deriv χ t)]
      exact (mul_le_mul_of_nonneg_left ((hC t).trans (le_add_of_nonneg_right zero_le_one))
        (abs_nonneg s)).trans_lt ((lt_div_iff₀ (by positivity : 0 < C + 1)).mp hs)
    linarith only [(abs_lt.mp hlt).1]

private theorem surjective_collar_shift {w : ℝ} {g : ℝ → ℝ}
    (hg : Continuous g) (hfixed : ∀ t, w ≤ |t| → g t = t) : Surjective g := by
  intro y
  rcases le_or_gt w |y| with hy | hy
  · exact ⟨y,hfixed _ hy⟩
  obtain ⟨ha,hb⟩ := abs_lt.mp hy
  have hw : 0 < w := (abs_nonneg y).trans_lt hy
  have hy' : y ∈ Icc (g (-w)) (g w) := by
    rw [hfixed (-w) (by rw [abs_neg,abs_of_pos hw]), hfixed w (le_abs_self _)]
    exact ⟨ha.le,hb.le⟩
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (ha.le.trans hb.le) hg.continuousOn hy'
  exact ⟨x,hx⟩

/-- The inverse is smooth jointly in the displacement and the output height.
Local implicit solutions equal the chosen inverse by strict monotonicity. -/
private theorem contDiffAt_collar_inverse {ε : ℝ} {L : ℝ × ℝ → ℝ}
    (hL : ContDiff ℝ ∞ L)
    (hd : ∀ s, |s| < ε → ∀ t, 0 < deriv (fun z ↦ L (s,z)) t)
    (hsurj : ∀ s, Surjective fun t ↦ L (s,t))
    (p : ℝ × ℝ) (hp : |p.1| < ε) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ invFun (fun t ↦ L (q.1,t)) q.2) p := by
  let z := invFun (fun t ↦ L (p.1,t)) p.2
  let G (q : (ℝ × ℝ) × ℝ) := L (q.1.1,q.2) - q.1.2
  have hG : ContDiffAt ℝ ∞ G (p,z) :=
    ((hL.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).sub
      (contDiff_snd.comp contDiff_fst)).contDiffAt
  have hz : G (p,z) = 0 := sub_eq_zero.mpr (rightInverse_invFun (hsurj p.1) p.2)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hi : (fderiv ℝ G (p,z) ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    have h₁ := (hG.differentiableAt hn).hasFDerivAt.comp z (hasFDerivAt_prodMk_right p z)
    have hslice : ContDiff ℝ ∞ (fun t ↦ L (p.1,t)) :=
      hL.comp (contDiff_const.prodMk contDiff_id)
    have h₂ : HasDerivAt (fun t ↦ G (p,t)) (deriv (fun t ↦ L (p.1,t)) z) z :=
      ((hslice.differentiable hn) z).hasDerivAt.sub_const p.2
    rw [h₁.unique (hasDerivAt_iff_hasFDerivAt.mp h₂)]
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (hd p.1 hp z).ne'),?_⟩
    ext
    simp
  refine (hG.contDiffAt_implicitFunction hn hi).congr_of_eventuallyEq ?_
  filter_upwards [hG.eventually_apply_implicitFunction hn hi,
    (continuous_fst.abs.continuousAt (x := p)).preimage_mem_nhds (gt_mem_nhds hp)] with q hq hq'
  have he : L (q.1,hG.implicitFunction hn hi q) = q.2 := sub_eq_zero.mp (hq.trans hz)
  exact (strictMono_of_deriv_pos (hd q.1 hq')).injective
    ((rightInverse_invFun (hsurj q.1) q.2).trans he.symm)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M]

/-- For a fixed collar width, every sufficiently small smooth displacement gives
a smooth adjustment taking the zero section to its graph. This is translation on
the middle half, preserves the base and the order on each vertical line, and is
the identity on both ends. Its inverse takes the strict subgraph to negative height. -/
public theorem exists_smoothCollarAdjustment (I : ModelWithCorners ℝ E H) {w : ℝ} (hw : 0 < w) :
    ∃ ε > 0, ∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u → (∀ x, |u x| < ε) →
      ∃ e : Diffeomorph (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (M × ℝ) (M × ℝ) ∞,
        (∀ x t, (e (x,t)).1 = x) ∧
        (∀ x, StrictMono fun t ↦ (e (x,t)).2) ∧
        (∀ x t, |t| ≤ w / 2 → e (x,t) = (x,t + u x)) ∧
        (∀ x t, w ≤ |t| → e (x,t) = (x,t) ∧ e.symm (x,t) = (x,t)) ∧
        (∀ x t, (e (x,t)).2 < u x ↔ t < 0) ∧
        (∀ x t, (e.symm (x,t)).2 < 0 ↔ t < u x) := by
  obtain ⟨ε,L,hε,hL,hmid,hfix,hd⟩ := exists_collar_shift hw
  have hsurj (s) : Surjective (fun t ↦ L (s,t)) :=
    surjective_collar_shift (hL.continuous.comp (continuous_const.prodMk continuous_id)) (hfix s)
  refine ⟨ε,hε,?_⟩
  intro u hu hsmall
  have hm (x) : StrictMono fun t ↦ L (u x,t) := strictMono_of_deriv_pos (hd _ (hsmall x))
  let G (p : ℝ × ℝ) := invFun (fun t ↦ L (p.1,t)) p.2
  let U (p : M × ℝ) := (u p.1,p.2)
  have hU : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ U :=
    (hu.comp contMDiff_fst).prodMk_space contMDiff_snd
  have hG : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (G ∘ U) := fun p ↦
    (contDiffAt_collar_inverse hL hd hsurj (U p) (hsmall p.1)).contMDiffAt.comp p (hU p)
  let e : Diffeomorph (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (M × ℝ) (M × ℝ) ∞ :=
    { toFun := fun p ↦ (p.1,L (U p))
      invFun := fun p ↦ (p.1,G (U p))
      left_inv := fun p ↦ Prod.ext rfl (leftInverse_invFun (hm p.1).injective p.2)
      right_inv := fun p ↦ Prod.ext rfl (rightInverse_invFun (hsurj (u p.1)) p.2)
      contMDiff_toFun := contMDiff_fst.prodMk (hL.contMDiff.comp hU)
      contMDiff_invFun := contMDiff_fst.prodMk hG }
  have hz (x) : L (u x,0) = u x := by
    rw [hmid _ _ (by rw [abs_zero]; exact (half_pos hw).le), zero_add]
  refine ⟨e,fun _ _ ↦ rfl,hm,fun x t ht ↦ Prod.ext rfl (hmid _ _ ht),?_,?_,?_⟩
  · intro x t ht
    have h : e (x,t) = (x,t) := Prod.ext rfl (hfix _ _ ht)
    exact ⟨h,(congrArg e.symm h).symm.trans (e.symm_apply_apply _)⟩
  · intro x t
    change L (u x,t) < u x ↔ t < 0
    simpa only [hz] using ((hm x).lt_iff_lt (a := t) (b := 0))
  · intro x t
    have hr : L (u x,G (u x,t)) = t := rightInverse_invFun (hsurj (u x)) t
    change G (u x,t) < 0 ↔ t < u x
    simpa only [hr,hz] using ((hm x).lt_iff_lt (a := G (u x,t)) (b := 0)).symm

end LeanGeometry.Ilmanen1995
