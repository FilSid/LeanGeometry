module

public import Mathlib.Analysis.Complex.Basic

/-! # A common radius for translated complex discs -/

public section
namespace LeanGeometry

open Filter Set Metric
open scoped Topology

/-- If `h` does not vanish on a punctured disc in the direction `v`, then all
nearby centers admit discs of the same positive radius in `U` on whose
boundary circles `h` does not vanish. -/
theorem exists_closedBall_eventually_ne_zero_sphere {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {c v : E} {h : E → ℂ} {U : Set E}
    (hu : U ∈ 𝓝 c) (hc : ContinuousOn h U)
    (hv : ∀ᶠ t : ℂ in 𝓝[≠] 0, h (c + t • v) ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 c,
      (∀ t ∈ closedBall (0 : ℂ) r, y + t • v ∈ U) ∧
      ∀ t ∈ sphere (0 : ℂ) r, h (y + t • v) ≠ 0 := by
  have hline : Continuous (fun t : ℂ ↦ c + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hi : ∀ᶠ t : ℂ in 𝓝 0, c + t • v ∈ interior U := by
    apply hline.continuousAt.eventually
    exact isOpen_interior.eventually_mem (by simpa using mem_interior_iff_mem_nhds.mpr hu)
  have hn : ∀ᶠ t : ℂ in 𝓝 0, t ≠ 0 → h (c + t • v) ≠ 0 :=
    eventually_nhdsWithin_iff.mp hv
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.eventually_iff.mp (hi.and hn)
  have hF : Continuous (fun q : E × ℂ ↦ q.1 + q.2 • v) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  refine ⟨r, hr, Eventually.and ?_ ?_⟩
  · apply (isCompact_closedBall (0 : ℂ) r).eventually_forall_of_forall_eventually
    intro t ht
    exact hF.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp (hs ht).1)
  · apply (isCompact_sphere (0 : ℂ) r).eventually_forall_of_forall_eventually
    intro t ht
    have ht0 : t ≠ 0 := dist_pos.mp (by rw [mem_sphere.mp ht]; exact hr)
    obtain ⟨hi', hn'⟩ := hs (sphere_subset_closedBall ht)
    exact (hF.continuousAt (x := (c, t))).eventually
      ((hc.continuousAt (mem_interior_iff_mem_nhds.mp hi')).eventually_ne (hn' ht0))

end LeanGeometry
