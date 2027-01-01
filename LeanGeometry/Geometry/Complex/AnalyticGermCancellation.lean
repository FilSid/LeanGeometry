module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Convex

/-! # Equality of analytic germs away from a zero set -/

public section
namespace LeanGeometry

open Filter Metric
open scoped Topology

/-- If two analytic germs agree wherever a nonzero analytic germ does not
vanish, then they agree on a neighborhood of the center. -/
theorem eventuallyEq_of_analyticAt_of_eq_off_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {c : E} {h f g : E → ℂ} (hh : AnalyticAt ℂ h c)
    (hn : ¬ (∀ᶠ y in 𝓝 c, h y = 0)) (hf : AnalyticAt ℂ f c) (hg : AnalyticAt ℂ g c)
    (he : ∀ᶠ y in 𝓝 c, h y ≠ 0 → f y = g y) :
    f =ᶠ[𝓝 c] g := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hf.eventually_analyticAt.and (hg.eventually_analyticAt.and
      (hh.eventually_continuousAt.and he)))
  have hf' : AnalyticOnNhd ℂ f (ball c r) := fun _ hy ↦ (hball hy).1
  have hg' : AnalyticOnNhd ℂ g (ball c r) := fun _ hy ↦ (hball hy).2.1
  obtain ⟨x, hx, hx'⟩ : ∃ x ∈ ball c r, h x ≠ 0 := by
    by_contra hzero
    apply hn
    filter_upwards [ball_mem_nhds c hr] with y hy
    exact not_ne_iff.mp fun hne ↦ hzero ⟨y, hy, hne⟩
  have heq : f =ᶠ[𝓝 x] g := by
    filter_upwards [isOpen_ball.mem_nhds hx, (hball hx).2.2.1.eventually_ne hx'] with y hy hne
    exact (hball hy).2.2.2 hne
  have hall := hf'.eqOn_of_preconnected_of_eventuallyEq hg' (convex_ball c r).isPreconnected hx heq
  filter_upwards [ball_mem_nhds c hr] with y hy
  exact hall hy

end LeanGeometry
