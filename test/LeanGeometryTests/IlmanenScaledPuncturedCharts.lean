module

import LeanGeometry.Ilmanen1995.ScaledPuncturedCharts
import LeanGeometry.Ilmanen1995.PuncturedEndStretch
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Util.AssertNoSorry

/-! # Stretching ends from the original puncture filling at scale `3δ/R` -/

namespace LeanGeometryTests.IlmanenScaledPuncturedCharts

open Function Set TopologicalSpace Topology TauCeti LeanGeometry.Ilmanen1995
open scoped ContDiff Manifold

local notation "IC" => 𝓘(ℝ, ℂ)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

-- The original filling need not have a finite index set.
example {Y ι : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {φ : ι → 𝔻* → Y}
    (hφ : ∀ i, IsOpenEmbedding (φ i))
    (hatlas : ∀ i, PunctureFilling.puncturedDiscChart (hφ i) ∈
      IsManifold.maximalAtlas IC ∞ Y)
    {l : ι → ℝ} (hl : ∀ i, 0 < l i) (hl1 : ∀ i, l i < 1) :
    ∃ e : ι → OpenPartialHomeomorph Y ℂ,
      (∀ i, (e i).target = Metric.ball (0 : ℂ) 1 \ {0}) ∧
      (∀ i, (e i).source = φ i '' {z | ‖(z : ℂ)‖ < l i}) ∧
      (∀ i, ContMDiffOn IC IC ∞ (e i) (e i).source) ∧
      (∀ i, ContMDiffOn IC IC ∞ (e i).symm (e i).target) ∧
      (∀ i (z : 𝔻*), e i (φ i z) = (l i)⁻¹ • (z : ℂ)) :=
  exists_scaledPuncturedCharts hφ hatlas hl hl1

-- The ambient excision radius δ becomes 1/3 in the scaled end charts.
example {Y ι E : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]
    [Finite ι] [NormedAddCommGroup E] (U : Opens Y) {φ : ι → 𝔻* → Y}
    (hφ : ∀ i, IsOpenEmbedding (φ i))
    (hatlas : ∀ i, PunctureFilling.puncturedDiscChart (hφ i) ∈
      IsManifold.maximalAtlas IC ∞ Y)
    {f : Y → E} (hf : Continuous f) {c : ι → E} (havoid : ∀ i y, f y ≠ c i)
    {R δ : ι → ℝ} (hR : ∀ i, 0 < R i) (hδ : ∀ i, 0 < δ i)
    (hsmall : ∀ i, 3 * δ i < R i)
    (hrad : ∀ i (z : 𝔻*), ‖f (φ i z) - c i‖ = R i * ‖(z : ℂ)‖)
    (A : ι → Set Y) (hA : ∀ i, A i = φ i '' {z | ‖(z : ℂ)‖ < 3 * δ i / R i})
    (hsub : ∀ i, A i ⊆ U) (hd : Pairwise (Disjoint on A)) :
    ∃ V : Opens Y,
      (V : Set Y) = (U : Set Y) \ ⋃ i, A i ∩ f ⁻¹' Metric.closedBall (c i) (δ i) ∧
      ∃ F : Diffeomorph IC IC V U ∞, ∀ x : V, x.val ∉ ⋃ i, A i → (F x).val = x.val := by
  let l (i : ι) := 3 * δ i / R i
  have hp (i : ι) : 0 < 3 * δ i := mul_pos (by norm_num) (hδ i)
  have hl (i : ι) : 0 < l i := div_pos (hp i) (hR i)
  have hl1 (i : ι) : l i < 1 := (div_lt_one (hR i)).mpr (hsmall i)
  obtain ⟨e, ht, hs, hforw, hinv, he⟩ := exists_scaledPuncturedCharts hφ hatlas hl hl1
  have hsA : (fun i ↦ (e i).source) = A := funext fun i ↦ (hs i).trans (hA i).symm
  have hc (i : ι) := isClosed_scaledPuncturedChart (ht i) (hs i) (he i) (hl i) hf
    (havoid i) (hrad i)
  have hin (i : ι) : (e i).source ⊆ U := (congrFun hsA i).symm ▸ hsub i
  have hdisj : Pairwise (Disjoint on fun i ↦ (e i).source) := by rwa [hsA]
  obtain ⟨V, hV, F, hF, _⟩ := exists_puncturedEnd_stretch U e (fun _ ↦ 1 / 3)
    ht hin hdisj hforw hinv (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hc
  refine ⟨V, ?_, F, fun x hx ↦ hF x (fun i hi ↦ ?_)⟩
  · rw [hV]
    congr 1
    apply iUnion_congr
    intro i
    rw [← congrFun hsA i]
    ext y
    refine and_congr_right fun hy ↦ ?_
    have h := norm_sub_eq_scaledPuncturedChart (hs i) (he i) (hl i) (hrad i) y hy
    have hi : R i * l i = 3 * δ i := by
      rw [mul_comm, show l i = 3 * δ i / R i from rfl, div_mul_cancel₀ _ (hR i).ne']
    rw [mem_preimage, Metric.mem_closedBall, dist_eq_norm, h, hi,
      ← mul_le_mul_iff_right₀ (hp i), show 3 * δ i * (1 / 3) = δ i by ring]
  · exact (hx (mem_iUnion.mpr ⟨i, congrFun hsA i ▸ hi⟩)).elim

assert_no_sorry exists_scaledPuncturedCharts
assert_no_sorry norm_sub_eq_scaledPuncturedChart
assert_no_sorry isClosed_scaledPuncturedChart

end LeanGeometryTests.IlmanenScaledPuncturedCharts
