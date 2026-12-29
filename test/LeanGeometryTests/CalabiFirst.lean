module

import LeanGeometry.KahlerRicciFlow.CalabiFirst
import LeanGeometry.KahlerRicciFlow.TimeSlab
import Mathlib.Util.AssertNoSorry

open KAWA Set Matrix
open scoped ENNReal Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [CompactSpace X] [T2Space X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

assert_no_sorry KAWA.chart_derivative_bound_of_calabi_heat

example (hb : IsKahler b)
    {U : Set X} (hU : IsOpen U) (e : Chart n X) {L : Set V} (hL : IsCompact L)
    (hs : L ⊆ e.val.target) (hin : ∀ z ∈ L, e.val.symm z ∈ U)
    {N A : ℝ} (hN : 0 < N) (hA : 0 ≤ A) :
    ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ, ∀ (τ : ℝ≥0∞)
      (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v, Complex.I • v] ≤ (w t).val j z ![v, Complex.I • v] ∧
          (w t).val j z ![v, Complex.I • v] ≤ N * b.val j z ![v, Complex.I • v]) →
      (∀ t : ℝ, 0 < t → ENNReal.ofReal t < τ → ∀ (hg : IsKahler (w t)), ∀ x ∈ U,
        let S := calabiFunction hb hg
        let j : Chart n X := ⟨chartAt V x, chart_mem_atlas _ _⟩
        ∃ P : Mat, (metricMatrix (w t) j (j.val x))⁻¹ = P * Pᴴ ∧
          deriv (fun s ↦ calabiEnergy b (w s) j (j.val x)) t - complexLaplacian hg S x ≤
            A * (1 + S x) - calabiDissipation b (w t) j (j.val x) P) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ z ∈ L,
        ‖iteratedFDeriv ℝ 1 ((w t).val e) z‖ ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t → ‖iteratedFDeriv ℝ 1 ((w t).val e) z‖ ≤ C ε) :=
  chart_derivative_bound_of_calabi_heat hb hU e hL hs hin hN hA

-- A pointwise evolution estimate on unnormalized unit slabs suffices
-- for the first spatial derivative in the negative-class application.
example (hb : IsKahler b) (hneg : -firstChernClass b hb ∈ kahlerCone n X)
    (e : Chart n X) {L : Set V} (hL : IsCompact L) (hs : L ⊆ e.val.target)
    (hevol : ∀ D : ℝ, 0 < D → ∃ A : ℝ, 0 ≤ A ∧
      ∀ (a : ↥(closedForms n X)) (w : ℝ → ↥(closedForms n X)) (_hw : IsKahlerRicciFlow a w 1),
        (∀ σ ∈ Ico (0 : ℝ) 1, ∀ (f : Chart n X) y, y ∈ f.val.target → ∀ v : V,
          D⁻¹ * b.val f y ![v,Complex.I • v] ≤ (w σ).val f y ![v,Complex.I • v] ∧
          (w σ).val f y ![v,Complex.I • v] ≤ D * b.val f y ![v,Complex.I • v]) →
        ∀ t ∈ Ioo (0 : ℝ) 1, ∀ hg : IsKahler (w t), ∀ x : X,
          let S := calabiFunction hb hg
          let j : Chart n X := ⟨chartAt V x, chart_mem_atlas _ _⟩
          ∃ P : Mat, (metricMatrix (w t) j (j.val x))⁻¹ = P * Pᴴ ∧
            deriv (fun s ↦ calabiEnergy b (w s) j (j.val x)) t - complexLaplacian hg S x ≤
              A * (1 + S x) - calabiDissipation b (w t) j (j.val x) P) :
    ∃ C : ℝ, ∀ w, IsKahlerRicciFlowOn b w ⊤ → ∀ t : ℝ, Real.log (3/2) ≤ t →
      ∀ z ∈ L, ‖iteratedFDeriv ℝ 1 ((normalizeFlow w t).val e) z‖ ≤ C := by
  apply negative_normalized_chart_bound_of_midpoint hb hneg e 1 L hL hs
  intro _ D hD
  obtain ⟨A,hA,h⟩ := hevol D hD
  obtain ⟨C,hC⟩ := chart_derivative_bound_of_calabi_heat hb isOpen_univ e hL hs
    (fun _ _ ↦ mem_univ _) hD hA
  refine ⟨C (1/2), ?_⟩
  intro a w hw hc z hz
  have ha := hw.2.2.choose 0 ⟨le_rfl,zero_lt_one⟩
  rw [hw.2.1] at ha
  obtain ⟨_,H⟩ := hC a ha
  have ht : (1/2 : ℝ) ∈ Ico (0 : ℝ) 1 := by constructor <;> norm_num
  have ht' := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ht.2
  have hflow := (isKahlerRicciFlowOn_ofReal_iff zero_lt_one).mpr hw
  have hlt {s : ℝ} (hs : ENNReal.ofReal s < ENNReal.ofReal 1) : s < 1 :=
    (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hs
  exact (H _ w hflow (fun s h₀ h₁ f y hy _ ↦ hc s ⟨h₀,hlt h₁⟩ f y hy)
    (fun s h₀ h₁ hg x _ ↦ h a w hw hc s ⟨h₀,hlt h₁⟩ hg x) _ ht.1 ht' z hz).2 _
    (by norm_num) le_rfl
