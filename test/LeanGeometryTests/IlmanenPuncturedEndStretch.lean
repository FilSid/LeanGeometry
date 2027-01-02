module

import LeanGeometry.Ilmanen1995.PuncturedEndStretch
import Mathlib.Util.AssertNoSorry

/-! # Excision at the ambient radii in the punctured end charts -/

namespace LeanGeometryTests.IlmanenPuncturedEndStretch

open Function Set TopologicalSpace LeanGeometry.Ilmanen1995
open scoped ContDiff Manifold

local notation "IC" => 𝓘(ℝ, ℂ)

-- Several ends may have the same center and different chart radii.
example {X ι E : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [Finite ι]
    [NormedAddCommGroup E] (U : Opens X) (e : ι → OpenPartialHomeomorph X ℂ)
    (ιX : X → E) (q : ι → E) (R : ι → ℝ) (r : E → ℝ)
    (ht : ∀ i, (e i).target = Metric.ball (0 : ℂ) 1 \ {0})
    (hs : ∀ i, (e i).source ⊆ U)
    (hd : Pairwise (Disjoint on fun i ↦ (e i).source))
    (hf : ∀ i, ContMDiffOn IC IC ∞ (e i) (e i).source)
    (hg : ∀ i, ContMDiffOn IC IC ∞ (e i).symm (e i).target)
    (hR : ∀ i, 0 < R i) (hr : ∀ i, 0 < r (q i)) (hrR : ∀ i, r (q i) < R i / 2)
    (hrad : ∀ i, ∀ x ∈ (e i).source, ‖ιX x - q i‖ = R i * ‖e i x‖)
    (hc : ∀ i, IsClosed {x ∈ (e i).source | ‖e i x‖ ≤ 3 / 4}) :
    ∃ V : Opens X,
      (V : Set X) = (U : Set X) \ ⋃ i,
        (e i).source ∩ ιX ⁻¹' Metric.closedBall (q i) (r (q i)) ∧
      ∃ F : Diffeomorph IC IC V U ∞,
        (∀ x : V, x.val ∉ ⋃ i, (e i).source → (F x).val = x.val) ∧
        (∀ x : U, x.val ∉ ⋃ i, (e i).source → (F.symm x).val = x.val) := by
  have hratio (i : ι) : r (q i) / R i < 1 / 2 := (div_lt_iff₀ (hR i)).mpr (by
    simpa only [one_div, inv_mul_eq_div] using hrR i)
  obtain ⟨V, hV, F, hF, hG⟩ := exists_puncturedEnd_stretch U e (fun i ↦ r (q i) / R i)
    ht hs hd hf hg (fun i ↦ div_pos (hr i) (hR i)) hratio hc
  refine ⟨V, ?_, F, fun x hx ↦ hF x fun i hi ↦ ?_, fun x hx ↦ hG x fun i hi ↦ ?_⟩
  · rw [hV]
    congr 1
    apply iUnion_congr
    intro i
    ext x
    change (x ∈ (e i).source ∧ ‖e i x‖ ≤ r (q i) / R i) ↔
      x ∈ (e i).source ∧ ιX x ∈ Metric.closedBall (q i) (r (q i))
    refine and_congr_right fun hi ↦ ?_
    rw [le_div_iff₀ (hR i), Metric.mem_closedBall, dist_eq_norm, hrad i x hi, mul_comm]
  · exact (hx (mem_iUnion.mpr ⟨i, hi⟩)).elim
  · exact (hx (mem_iUnion.mpr ⟨i, hi⟩)).elim

assert_no_sorry exists_puncturedEnd_stretch

end LeanGeometryTests.IlmanenPuncturedEndStretch
