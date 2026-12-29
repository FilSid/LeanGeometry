module

import LeanGeometry.KahlerRicciFlow.CalabiUniform
import Mathlib.Util.AssertNoSorry

open KAWA Matrix Set
open scoped Manifold ContDiff ENNReal

assert_no_sorry KAWA.exists_calabi_evolution_of_comparison
assert_no_sorry KAWA.chart_derivative_bound_of_comparison

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

example (hb : IsKahler b) {N : ℝ} (hN : 0 < N) :
    ∃ A : ℝ, 0 < A ∧ ∀ {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T t : ℝ},
      IsKahlerRicciFlow w₀ w T → t ∈ Ioo 0 T → ∀ (hg : IsKahler (w t)) (x : X),
      (∀ j : Chart n X, x ∈ j.val.source → ∀ v : V,
        N⁻¹ * b.val j (j.val x) ![v, Complex.I • v] ≤ (w t).val j (j.val x) ![v, Complex.I • v] ∧
        (w t).val j (j.val x) ![v, Complex.I • v] ≤ N * b.val j (j.val x) ![v, Complex.I • v]) →
      let S := calabiFunction hb hg
      ∃ Y : ℝ, 0 ≤ Y ∧ gradientNormSq hg S x ≤ 2 * S x * Y ∧
        ∀ j : Chart n X, x ∈ j.val.source →
          deriv (fun s ↦ calabiEnergy b (w s) j (j.val x)) t -
            complexLaplacian hg S x ≤ A * (1 + S x) - Y :=
  exists_calabi_evolution_of_comparison hb hN

example (hb : IsKahler b) {U : Set X} (hU : IsOpen U) (e : Chart n X)
    {L : Set V} (hL : IsCompact L) (hs : L ⊆ e.val.target)
    (hin : ∀ z ∈ L, e.val.symm z ∈ U) {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ, ∀ (τ : ℝ≥0∞)
      (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v, Complex.I • v] ≤ (w t).val j z ![v, Complex.I • v] ∧
          (w t).val j z ![v, Complex.I • v] ≤ N * b.val j z ![v, Complex.I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ z ∈ L,
        ‖iteratedFDeriv ℝ 1 ((w t).val e) z‖ ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t → ‖iteratedFDeriv ℝ 1 ((w t).val e) z‖ ≤ C ε) :=
  chart_derivative_bound_of_comparison hb hU e hL hs hin hN

-- On an immortal flow the same delayed constant works for every initial metric.
example (hb : IsKahler b) {U : Set X} (hU : IsOpen U) (e : Chart n X)
    {L : Set V} (hL : IsCompact L) (hs : L ⊆ e.val.target)
    (hin : ∀ z ∈ L, e.val.symm z ∈ U) {N ε : ℝ} (hN : 0 < N) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (a : ↥(closedForms n X)) (w : ℝ → ↥(closedForms n X)),
      IsKahlerRicciFlowOn a w ⊤ →
      (∀ t : ℝ, 0 ≤ t → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v, Complex.I • v] ≤ (w t).val j z ![v, Complex.I • v] ∧
          (w t).val j z ![v, Complex.I • v] ≤ N * b.val j z ![v, Complex.I • v]) →
      ∀ t : ℝ, ε ≤ t → ∀ z ∈ L, ‖iteratedFDeriv ℝ 1 ((w t).val e) z‖ ≤ B := by
  obtain ⟨C,hC⟩ := chart_derivative_bound_of_comparison hb hU e hL hs hin hN
  refine ⟨C ε,?_⟩
  intro a w hw hc t ht z hz
  have hf := hw 1 zero_lt_one le_top
  obtain ⟨_, H⟩ := hC a (hf.initial_kahler zero_lt_one)
  exact (H ⊤ w hw (fun s h _ ↦ hc s h) t (hε.le.trans ht) ENNReal.ofReal_lt_top z hz).2 ε hε ht

-- The order-one input of negative_smooth_convergence_of_interior_estimate.
-- Choose a single bound before the initial metric on the unit interval.
example (hb : IsKahler b) (e : Chart n X) (K : Set V)
    (hK : IsCompact K) (hs : K ⊆ e.val.target) (D : ℝ) (hD : 0 < D) :
    ∃ A : ℝ, ∀ (a : ↥(closedForms n X)) (v : ℝ → ↥(closedForms n X)),
      IsKahlerRicciFlow a v 1 →
      (∀ σ ∈ Ico (0 : ℝ) 1, ∀ (f : Chart n X) y, y ∈ f.val.target → ∀ u : V,
        D⁻¹ * b.val f y ![u, Complex.I • u] ≤ (v σ).val f y ![u, Complex.I • u] ∧
        (v σ).val f y ![u, Complex.I • u] ≤ D * b.val f y ![u, Complex.I • u]) →
      ∀ z ∈ K, ‖iteratedFDeriv ℝ 1 ((v (1/2)).val e) z‖ ≤ A := by
  obtain ⟨C, hC⟩ := chart_derivative_bound_of_comparison hb isOpen_univ e hK hs
    (fun _ _ ↦ mem_univ _) hD
  refine ⟨C (1/2), ?_⟩
  intro a v hv hc z hz
  obtain ⟨_, H⟩ := hC a (hv.initial_kahler zero_lt_one)
  have hflow := (isKahlerRicciFlowOn_ofReal_iff zero_lt_one).mpr hv
  have hlt {s : ℝ} : ENNReal.ofReal s < ENNReal.ofReal 1 ↔ s < 1 :=
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one
  have ht : (0 : ℝ) < 1/2 := half_pos zero_lt_one
  exact (H _ v hflow (fun t ht ht' f y hy _ ↦ hc t ⟨ht, hlt.mp ht'⟩ f y hy)
    _ ht.le (hlt.mpr (half_lt_self zero_lt_one)) z hz).2 _ ht le_rfl
