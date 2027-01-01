module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected

/-! # Restricting a nonzero analytic germ to a complex line -/

public section
namespace LeanGeometry

open Filter Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {c : E} {h : E → ℂ}

/-- If the analytic germ of `h` at `c` is nonzero, there exists a vector `v`
such that `h (c + t • v)` is nonzero for all sufficiently small nonzero complex `t`. -/
theorem exists_eventually_ne_zero_along_line_of_analyticAt (hh : AnalyticAt ℂ h c)
    (hn : ¬ (∀ᶠ y in 𝓝 c, h y = 0)) :
    ∃ v : E, ∀ᶠ t : ℂ in 𝓝[≠] 0, h (c + t • v) ≠ 0 := by
  obtain ⟨r, hr, ha⟩ := hh.exists_ball_analyticOnNhd
  have hb : ∀ᶠ y in 𝓝 c, y ∈ ball c r := ball_mem_nhds c hr
  obtain ⟨y, hny, hy⟩ := ((not_eventually.mp hn).and_eventually hb).exists
  let γ (t : ℂ) := c + t • (y - c)
  have hg : AnalyticOnNhd ℂ (h ∘ γ) (closedBall (0 : ℂ) 1) := by
    intro t ht
    have hγ : γ t ∈ ball c r := by
      unfold γ
      rw [add_mem_ball_iff_norm, norm_smul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.mp ht))
        (mem_ball_iff_norm.mp hy)
    exact (ha _ hγ).comp (f := γ) (by unfold γ; fun_prop)
  refine ⟨y - c, ?_⟩
  by_contra hz
  have hz' : ∃ᶠ t in 𝓝[≠] (0 : ℂ), (h ∘ γ) t = 0 := hz
  have he := hg.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_closedBall
    (by simp : (0 : ℂ) ∈ closedBall (0 : ℂ) 1) hz'
  apply hny
  simpa [γ, add_comm c] using he (by simp : (1 : ℂ) ∈ closedBall (0 : ℂ) 1)

end LeanGeometry
