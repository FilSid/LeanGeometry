module

import LeanGeometry.Analysis.PDE.SmoothPasting
import LeanGeometry.Geometry.Kahler.SmoothMetricFamily
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry
open Set Filter
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Set E} {T : ℝ} {u v : E × ℝ → F}

assert_no_sorry LeanGeometry.contDiffOn_paste_time

example (ho : IsOpen Ω) (hT : 0 < T)
    (hu : ContDiffOn ℝ ∞ u (Ω ×ˢ Icc 0 T)) (hv : ContDiff ℝ ∞ v)
    (he : ∀ k : ℕ, ∀ x ∈ Ω, iteratedFDerivWithin ℝ k u (Ω ×ˢ Icc 0 T) (x, 0) =
      iteratedFDeriv ℝ k v (x, 0)) :
    ContDiffOn ℝ ∞ (fun p ↦ if p.2 < 0 then v p else u p) (Ω ×ˢ Iio T) :=
  contDiffOn_paste_time ho hT hu hv he

-- Recover the local extension used for KAWA, with the time coordinate placed first.
example (ho : IsOpen Ω) (hT : 0 < T)
    (hu : ContDiffOn ℝ ∞ u (Ω ×ˢ Icc 0 T)) (hv : ContDiff ℝ ∞ v)
    (he : ∀ k : ℕ, ∀ x ∈ Ω, iteratedFDerivWithin ℝ k u (Ω ×ˢ Icc 0 T) (x, 0) =
      iteratedFDeriv ℝ k v (x, 0)) :
    KAWA.LocallySmoothOnProduct (Ico 0 T) Ω (fun t x ↦ u (x, t)) := by
  intro t x ht hx
  have h := contDiffOn_paste_time ho hT hu hv he
  have hg := h.contDiffAt ((ho.prod isOpen_Iio).mem_nhds
    (show (x, t) ∈ Ω ×ˢ Iio T from ⟨hx, ht.2⟩))
  refine ⟨fun p ↦ if p.1 < 0 then v (p.2, p.1) else u (p.2, p.1),
    hg.comp (t, x) (contDiffAt_snd.prodMk contDiffAt_fst), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (ite_eq_right (not_lt.mpr hp.1.1)).symm

end LeanGeometry
