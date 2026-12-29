module

import LeanGeometry.KahlerRicciFlow.CalabiDerivative
import LeanGeometry.KahlerRicciFlow.TimeSlab
import Mathlib.Util.AssertNoSorry

open KAWA Set Complex
open scoped Manifold ContDiff Matrix.Norms.Elementwise ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [CompactSpace X] [T2Space X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

example {G : M} (hG : G.PosDef) (A : Fin n → M) (r i j : Fin n) :
    ‖A r i j‖ ^ 2 ≤ (traceTensorSquare G G A).re *
      ((G r r).re * (G i i).re * (G j j).re) :=
  norm_sq_le_traceTensorSquare_mul_diag hG A r i j

variable (hb : IsKahler b) (e : Chart n X) {K : Set (Fin n → ℂ)}
  (hK : IsCompact K) (hs : K ⊆ e.val.target) {N : ℝ} (hN : 0 < N)

include hb hK hs hN in
example :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ↥(closedForms n X), IsKahler g → ∀ z ∈ K,
      (∀ v : V, g.val e z ![v,I • v] ≤ N * b.val e z ![v,I • v]) →
      ‖iteratedFDeriv ℝ 1 (g.val e) z‖ ^ 2 ≤ C * (1 + calabiEnergy b g e z) :=
  exists_chart_derivative_sq_bound_of_metric_upper hb e hK hs hN

include hb hK hs hN in
example (E : ℝ) :
    ∃ C : ℝ, ∀ g : ↥(closedForms n X), IsKahler g → ∀ z ∈ K,
      (∀ v : V, g.val e z ![v,I • v] ≤ N * b.val e z ![v,I • v]) →
      calabiEnergy b g e z ≤ E → ‖iteratedFDeriv ℝ 1 (g.val e) z‖ ≤ C :=
  exists_chart_derivative_bound_of_calabiEnergy hb e hK hs hN E

include hb hK hs hN in
example :
    ∃ D C : ℝ, 0 < D ∧ 0 < C ∧ ∀ (U : Set X) (a : ↥(closedForms n X)) (T : ℝ)
      (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow a w T),
      (∀ t ∈ Ico 0 T, ∀ (f : Chart n X) y, y ∈ f.val.target → f.val.symm y ∈ U →
        ∀ v : V, N⁻¹ * b.val f y ![v, I • v] ≤ (w t).val f y ![v, I • v] ∧
          (w t).val f y ![v, I • v] ≤ N * b.val f y ![v, I • v]) →
      ∀ t (ht : t ∈ Ico 0 T), ∀ z ∈ K, e.val.symm z ∈ U →
        let x := e.val.symm z
        derivWithin (fun s ↦ metricTrace hb (w s) x) (Ico 0 T) t -
          complexLaplacian (hw.2.2.choose t ht) (metricTrace hb (w t)) x +
          ‖iteratedFDeriv ℝ 1 ((w t).val e) z‖ ^ 2 / D ≤ C :=
  trace_heat_chart_derivative_on hb e hK hs hN

-- Use the estimate in the unit-slab reduction. The uniform midpoint energy
-- estimate is an open input. In particular there is no dependence on a.
include hb hK hs in
example (hneg : -firstChernClass b hb ∈ kahlerCone n X)
    (hmid : ∀ D : ℝ, 0 < D → ∃ E : ℝ,
      ∀ (a : ↥(closedForms n X)) (v : ℝ → ↥(closedForms n X)),
        IsKahlerRicciFlow a v 1 →
        (∀ σ ∈ Ico (0 : ℝ) 1, ∀ (f : Chart n X) y, y ∈ f.val.target → ∀ u : V,
          D⁻¹ * b.val f y ![u,I • u] ≤ (v σ).val f y ![u,I • u] ∧
          (v σ).val f y ![u,I • u] ≤ D * b.val f y ![u,I • u]) →
        ∀ z ∈ K, calabiEnergy b (v (1/2)) e z ≤ E) :
    ∃ C : ℝ, ∀ w, IsKahlerRicciFlowOn b w ⊤ → ∀ t : ℝ, Real.log (3/2) ≤ t →
      ∀ z ∈ K, ‖iteratedFDeriv ℝ 1 ((normalizeFlow w t).val e) z‖ ≤ C := by
  apply negative_normalized_chart_bound_of_midpoint hb hneg e 1 K hK hs
  intro _ D hD
  obtain ⟨E,hE⟩ := hmid D hD
  obtain ⟨C,hC⟩ := exists_chart_derivative_bound_of_calabiEnergy hb e hK hs hD E
  refine ⟨C, ?_⟩
  intro a v hv hc z hz
  have ht : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 := by constructor <;> norm_num
  exact hC _ (hv.2.2.choose _ ht) z hz (fun u ↦ (hc _ ht e z (hs hz) u).2)
    (hE a v hv hc z hz)

assert_no_sorry KAWA.norm_sq_le_traceTensorSquare_mul_diag
assert_no_sorry KAWA.exists_chart_derivative_sq_bound_of_metric_upper
assert_no_sorry KAWA.exists_chart_derivative_bound_of_calabiEnergy
assert_no_sorry KAWA.trace_heat_chart_derivative_on
