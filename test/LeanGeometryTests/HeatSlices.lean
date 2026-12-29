module

import LeanGeometry.KahlerRicciFlow.HeatSlices
import Mathlib.Util.AssertNoSorry

namespace KAWA
open Set Filter Matrix
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w : ℝ → ↥(closedForms n X)} {S α : ℝ}
  {s : Finset X} {K : X → Set (Fin n → ℂ)} {e : X → Chart n X}
local notation "J" => Icc (0 : ℝ) 1
local notation "M" => Matrix (Fin n) (Fin n) ℂ

assert_no_sorry KAWA.SmoothMetricFamily.exists_inverse_slices

example (hw : SmoothMetricFamily w S) (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hα : 0 < α) (hl : α < 1) (L : M →L[ℝ] ℝ) :
    ∃ f : (↥J × ↥J) → ↥(chartPieces s K α), Continuous f ∧ ∀ d (p : ChartPoints s K),
      (f d).val.1 p =
        L ((metricMatrix (w (max d.1.val (min p.2.val.1 d.2.val))) (e p.1) p.2.val.2)⁻¹) :=
  hw.exists_inverse_slices hS hp hK hα hl L

-- Freeze at every left endpoint using a single interval length for the
-- requested tolerance. The same witnesses realize the entries on the slab.
example (hw : SmoothMetricFamily w S) (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hα : 0 < α) (hl : α < 1) (L : M →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b : ↥J, dist a b < δ →
      ∃ u v : ↥(chartPieces s K α), ‖u - v‖ < ε ∧
        (∀ p : ChartPoints s K, p.2.val.1 ∈ Icc a.val b.val →
          u.val.1 p = L ((metricMatrix (w p.2.val.1) (e p.1) p.2.val.2)⁻¹)) ∧
        ∀ p : ChartPoints s K, v.val.1 p = L ((metricMatrix (w a.val) (e p.1) p.2.val.2)⁻¹) := by
  obtain ⟨f,hf,he⟩ := hw.exists_inverse_slices (s := s) hS hp hK hα hl L
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hf)
    ε hε
  refine ⟨δ,hδ,fun a b hab ↦ ⟨f (a,b),f (a,a),?_,?_,?_⟩⟩
  · rw [← dist_eq_norm]
    apply h
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
    exact (dist_comm b a).trans_lt hab
  · intro p ht
    rw [he,min_eq_left ht.2,max_eq_right ht.1]
  intro p
  rw [he,max_eq_left (min_le_right _ _)]

end KAWA
