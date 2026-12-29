module

import LeanGeometry.KahlerRicciFlow.CalabiCutoff
import LeanGeometry.KahlerRicciFlow.TimeSlab
import Mathlib.Util.AssertNoSorry

open KAWA Set
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [CompactSpace X] [T2Space X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

example (hb : IsKahler b) (f : FunR) (x : X) :
    complexLaplacian hb (f * f) x =
      2 * f x * complexLaplacian hb f x + 2 * gradientNormSq hb f x :=
  complexLaplacian_mul_self hb f x

example (hb : IsKahler b) {U : Set X} (hU : IsOpen U)
    (e : Chart n X) {L : Set V} (hL : IsCompact L)
    (hs : L ⊆ e.val.target) (hin : ∀ z ∈ L, e.val.symm z ∈ U)
    {N A : ℝ} (hN : 0 < N) (hA : 0 ≤ A) :
    ∃ C : ℝ → ℝ, ∀ a : ↥(closedForms n X), IsKahler a → ∃ C₀ : ℝ, ∀ (T : ℝ)
      (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow a w T),
      (∀ t ∈ Ico 0 T, ∀ (j : Chart n X) z, z ∈ j.val.target → j.val.symm z ∈ U →
        ∀ v : V, N⁻¹ * b.val j z ![v, Complex.I • v] ≤ (w t).val j z ![v, Complex.I • v] ∧
          (w t).val j z ![v, Complex.I • v] ≤ N * b.val j z ![v, Complex.I • v]) →
      (∀ t (ht : t ∈ Ioo 0 T), ∀ x ∈ U,
        let hg := hw.2.2.choose t ⟨ht.1.le,ht.2⟩
        let S := calabiFunction hb hg
        let j : Chart n X := ⟨chartAt V x, chart_mem_atlas _ _⟩
        ∃ Y : ℝ, gradientNormSq hg S x ≤ 2 * (1 + S x) * Y ∧
          deriv (fun s ↦ calabiEnergy b (w s) j (j.val x)) t -
            complexLaplacian hg S x ≤ A * (1 + S x) - Y) →
      ∀ t ∈ Ico 0 T, ∀ z ∈ L,
        ‖iteratedFDeriv ℝ 1 ((w t).val e) z‖ ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t → ‖iteratedFDeriv ℝ 1 ((w t).val e) z‖ ≤ C ε) :=
  chart_derivative_bound_of_calabi_evolution hb hU e hL hs hin hN hA

-- A pointwise evolution estimate on unnormalized unit slabs suffices
-- for the first spatial derivative in the negative-class application.
example (hb : IsKahler b) (hneg : -firstChernClass b hb ∈ kahlerCone n X)
    (e : Chart n X) {L : Set V} (hL : IsCompact L) (hs : L ⊆ e.val.target)
    (hevol : ∀ D : ℝ, 0 < D → ∃ A : ℝ, 0 ≤ A ∧
      ∀ (a : ↥(closedForms n X)) (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow a w 1),
        (∀ σ ∈ Ico (0 : ℝ) 1, ∀ (f : Chart n X) y, y ∈ f.val.target → ∀ v : V,
          D⁻¹ * b.val f y ![v,Complex.I • v] ≤ (w σ).val f y ![v,Complex.I • v] ∧
          (w σ).val f y ![v,Complex.I • v] ≤ D * b.val f y ![v,Complex.I • v]) →
        ∀ t (ht : t ∈ Ioo 0 1), ∀ x : X,
          let hg := hw.2.2.choose t ⟨ht.1.le,ht.2⟩
          let S := calabiFunction hb hg
          let j : Chart n X := ⟨chartAt V x, chart_mem_atlas _ _⟩
          ∃ Y : ℝ, gradientNormSq hg S x ≤ 2 * (1 + S x) * Y ∧
            deriv (fun s ↦ calabiEnergy b (w s) j (j.val x)) t -
              complexLaplacian hg S x ≤ A * (1 + S x) - Y) :
    ∃ C : ℝ, ∀ w, IsKahlerRicciFlowOn b w ⊤ → ∀ t : ℝ, Real.log (3/2) ≤ t →
      ∀ z ∈ L, ‖iteratedFDeriv ℝ 1 ((normalizeFlow w t).val e) z‖ ≤ C := by
  apply negative_normalized_chart_bound_of_midpoint hb hneg e 1 L hL hs
  intro _ D hD
  obtain ⟨A,hA,h⟩ := hevol D hD
  obtain ⟨C,hC⟩ := chart_derivative_bound_of_calabi_evolution hb isOpen_univ e hL hs
    (fun _ _ ↦ mem_univ _) hD hA
  refine ⟨C (1/2), ?_⟩
  intro a w hw hc z hz
  have ha := hw.2.2.choose 0 ⟨le_rfl,zero_lt_one⟩
  rw [hw.2.1] at ha
  obtain ⟨_,H⟩ := hC a ha
  have ht : (1/2 : ℝ) ∈ Ico (0 : ℝ) 1 := by constructor <;> norm_num
  exact (H 1 w hw (fun t ht f y hy _ ↦ hc t ht f y hy)
    (fun t ht x _ ↦ h a w hw hc t ht x) _ ht z hz).2 _ (by norm_num) le_rfl

assert_no_sorry KAWA.complexLaplacian_mul_self
assert_no_sorry KAWA.chart_derivative_bound_of_calabi_evolution
