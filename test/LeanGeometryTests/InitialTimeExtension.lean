module

import LeanGeometry.Analysis.PDE.InitialTimeExtension
import LeanGeometry.Geometry.Kahler.SmoothMetricFamily
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry
open Set Filter
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω K : Set E} {T : ℝ} {u : E × ℝ → ℝ} {x : E}

assert_no_sorry LeanGeometry.exists_extension_near_initial_face
assert_no_sorry LeanGeometry.exists_extension_at_initial_time

example (ho : IsOpen Ω) (hT : 0 < T)
    (hu : ContDiffOn ℝ ∞ u (Ω ×ˢ Icc 0 T)) (hk : IsCompact K) (hko : K ⊆ Ω) :
    ∃ W : Set E, IsOpen W ∧ K ⊆ W ∧ W ⊆ Ω ∧ ∃ g : E × ℝ → ℝ,
      ContDiffOn ℝ ∞ g (W ×ˢ Iio T) ∧ EqOn g u (W ×ˢ Icc 0 T) :=
  exists_extension_near_initial_face ho hT hu hk hko

example (ho : IsOpen Ω) (hT : 0 < T)
    (hu : ContDiffOn ℝ ∞ u (Ω ×ˢ Icc 0 T)) (hx : x ∈ Ω) :
    ∃ g : E × ℝ → ℝ, ContDiffAt ℝ ∞ g (x, 0) ∧
      u =ᶠ[𝓝[Ω ×ˢ Icc 0 T] (x, 0)] g :=
  exists_extension_at_initial_time ho hT hu hx

-- Recover a smooth ambient extension at all the points required for KAWA.
example (ho : IsOpen Ω) (hT : 0 < T)
    (hu : ContDiffOn ℝ ∞ u (Ω ×ˢ Icc 0 T)) :
    KAWA.LocallySmoothOnProduct (Ico 0 T) Ω (fun t x ↦ u (x, t)) := by
  intro t x ht hx
  obtain ⟨W, hw, hxw, _, g, hg, he⟩ := exists_extension_near_initial_face ho hT hu
    isCompact_singleton (singleton_subset_iff.mpr hx)
  have hn := (hw.prod isOpen_Iio).mem_nhds
    (show (x, t) ∈ W ×ˢ Iio T from ⟨hxw (mem_singleton _), ht.2⟩)
  refine ⟨fun p ↦ g (p.2, p.1),
    (hg.contDiffAt hn).comp (t, x) (contDiffAt_snd.prodMk contDiffAt_fst), ?_⟩
  have hn' : Iio T ×ˢ W ∈ 𝓝 (t, x) :=
    (isOpen_Iio.prod hw).mem_nhds ⟨ht.2, hxw (mem_singleton _)⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn'] with p hp hp'
  exact (he (show (p.2, p.1) ∈ W ×ˢ Icc 0 T from ⟨hp'.2, hp.1.1, hp.1.2.le⟩)).symm

end LeanGeometry
