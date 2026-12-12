module

public import LeanGeometry.GMT.QValued.DLSOneSheet
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Variations in a single coordinate

For DLS Lemma 3.23, a minimizer with one sheet is equivalent to a
tuple of Sobolev elements whose gradients are orthogonal to all
gradients of zero-trace functions.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Bornology Set TauCeti
open scoped InnerProductSpace
attribute [local instance] matchingMetric
variable {m n : ℕ} {Ω : Opens (Source (m+1))}
    {f : Source (m+1) → Sym (Source n) 1} {w : Fin n → W1p volume Ω 2}
local notation "X" => Source (m+1)
local notation "W" => W1p volume Ω 2

/-- The scalar homogeneous weak Laplace equation tested on W¹,²₀. -/
@[expose] def DLSHarmonicJet (w : W1p volume Ω 2) : Prop :=
  ∀ v ∈ w1p0Submodule volume Ω 2, ⟪W1p.gradient w,W1p.gradient v⟫_ℝ = 0

private lemma inner_zero_of_min {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (h : ∀ t : ℝ, ‖x‖ ^ 2 ≤ ‖x + t • y‖ ^ 2) : ⟪x,y⟫_ℝ = 0 := by
  let F (t : ℝ) := ‖x‖ ^ 2 + 2 * (t * ⟪x,y⟫_ℝ) + t ^ 2 * ‖y‖ ^ 2
  have hmin : IsLocalMin F 0 := by
    apply Eventually.of_forall
    intro t
    change F 0 ≤ F t
    simpa [F,norm_add_sq_real,norm_smul,real_inner_smul_right,mul_pow,Real.norm_eq_abs]
      using h t
  have hd := (((hasDerivAt_id' (0:ℝ)).mul_const ⟪x,y⟫_ℝ).const_mul 2).const_add (‖x‖ ^ 2)
  have he := hmin.hasDerivAt_eq_zero
    (hd.add (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (‖y‖ ^ 2)))
  simpa using he

private theorem one_variation (hw : DLSOneLift f w) (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) (hf : IsDirMinimizing Ω f) (i : Fin n) (z : W)
    (hz : z ∈ w1p0Submodule volume Ω 2) :
    ‖W1p.gradient (w i)‖ ^ 2 ≤ ‖W1p.gradient (w i + z)‖ ^ 2 := by
  let v := Function.update w i (w i + z)
  obtain ⟨g,hg⟩ := dls_one_lift_realize v
  obtain ⟨a,ha,_⟩ := h.trace_exists hb (hw.energy hb).1
  have ht : HasSobolevTrace Ω g a := by
    apply (hg.trace h hb).mpr
    intro j
    have ht' := (hw.trace h hb).mp ha j
    by_cases hij : j = i
    · subst j
      have hk : dlsScalarTrace h hb z = 0 := by
        change z ∈ LinearMap.ker (dlsScalarTrace h hb).toLinearMap
        rwa [dlsScalarTrace_ker]
      simpa only [v,Function.update_self,map_add,hk,add_zero] using ht'
    simpa only [v,Function.update_of_ne hij] using ht'
  have he := (h.minimizing_iff hb (hw.energy hb) ha).mp hf _ _ _ (hg.energy hb) ht EventuallyEq.rfl
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add Finset.univ (fun j => ‖W1p.gradient (v j)‖ ^ 2) (Finset.mem_univ i)] at he
  have heq : ∑ j ∈ Finset.univ.erase i, ‖W1p.gradient (v j)‖ ^ 2 =
      ∑ j ∈ Finset.univ.erase i, ‖W1p.gradient (w j)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [show v j = w j from Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
  rw [heq,add_le_add_iff_left,show v i = w i + z from Function.update_self ..] at he
  exact he

set_option maxHeartbeats 520000 in
/-- The Dirichlet principle for a single sheet in coordinates. -/
theorem DLSOneLift.minimizing_iff (hw : DLSOneLift f w) (h : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) :
    IsDirMinimizing Ω f ↔ ∀ i, DLSHarmonicJet (w i) := by
  constructor
  · intro hf i z hz
    apply inner_zero_of_min
    intro t
    have he := one_variation hw h hb hf i (t • z) ((w1p0Submodule volume Ω 2).smul_mem t hz)
    rwa [W1p.gradient_add,← W1p.gradientL_apply (t • z),map_smul,W1p.gradientL_apply] at he
  intro hh
  obtain ⟨a,ha,_⟩ := h.trace_exists hb (hw.energy hb).1
  apply (h.minimizing_iff hb (hw.energy hb) ha).mpr
  intro g b e hg ht he
  obtain ⟨v,hv⟩ := dls_one_lift_exists h hb hg.1
  rw [hg.unique (hv.energy hb)]
  apply Finset.sum_le_sum
  intro i _
  have hz : v i - w i ∈ w1p0Submodule volume Ω 2 := by
    change v i - w i ∈ (w1p0Submodule volume Ω 2).toSubmodule
    rw [← dlsScalarTrace_ker h hb]
    change dlsScalarTrace h hb (v i - w i) = 0
    rw [map_sub,sub_eq_zero]
    exact Lp.ext (((hv.trace h hb).mp (ht.congr_boundary he) i).trans
      ((hw.trace h hb).mp ha i).symm)
  have h0 := hh i _ hz
  calc
    _ ≤ ‖W1p.gradient (w i) + W1p.gradient (v i - w i)‖ ^ 2 := by
      rw [norm_add_sq_real,h0,mul_zero,add_zero]
      exact le_add_of_nonneg_right (sq_nonneg _)
    _ = _ := by
      have heq : w i + (v i - w i) = v i := by rw [add_comm (w i),sub_add_cancel]
      rw [← W1p.gradient_add,heq]

end LeanGeometry.QValued
