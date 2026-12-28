module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Uniform bounds for the derivative of the smooth transition -/

public section
namespace LeanGeometry

open Filter Real Set
open scoped Topology ContDiff

/-- The transition has zero derivative on the open upper plateau. -/
theorem deriv_smoothTransition_eq_zero_of_one_lt {t : ℝ} (ht : 1 < t) :
    deriv smoothTransition t = 0 := by
  have he : smoothTransition =ᶠ[𝓝 t] fun _ ↦ 1 :=
    (lt_mem_nhds ht).mono fun _ h ↦ smoothTransition.one_of_one_le h.le
  rw [he.deriv_eq, deriv_const]

/-- The transition has a nonnegative, uniformly bounded derivative
on the whole real line. -/
theorem exists_deriv_smoothTransition_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, deriv smoothTransition t ∈ Icc (0 : ℝ) M := by
  have hs : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff (n := 1)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hs.continuous_deriv le_rfl).continuousOn
  have h₀ := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨M, h₀, fun t ↦ ⟨smoothTransition.monotone.deriv_nonneg, ?_⟩⟩
  rcases lt_or_ge t 0 with ht | ht
  · have he : smoothTransition =ᶠ[𝓝 t] fun _ ↦ 0 :=
      (gt_mem_nhds ht).mono fun _ h ↦ smoothTransition.zero_of_nonpos h.le
    rwa [he.deriv_eq, deriv_const]
  rcases le_or_gt t 1 with ht' | ht'
  · exact (le_abs_self _).trans (hM t ⟨ht, ht'⟩)
  · rwa [deriv_smoothTransition_eq_zero_of_one_lt ht']

end LeanGeometry
