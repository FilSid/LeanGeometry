module

import LeanGeometry.KahlerRicciFlow.CalabiLocal
import LeanGeometry.KahlerRicciFlow.TimeSlab
import Mathlib.Util.AssertNoSorry

open KAWA Set
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [CompactSpace X] [T2Space X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℝ), ℝ⟯

example (hb : IsKahler b) {K : Set X} (hK : IsCompact K)
    {N A : ℝ} (hN : 0 < N) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ↥(closedForms n X)) (T : ℝ)
      (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow a w T),
      (∀ t ∈ Ico 0 T, ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ K →
        ∀ v : V, N⁻¹ * b.val e z ![v, Complex.I • v] ≤ (w t).val e z ![v, Complex.I • v] ∧
          (w t).val e z ![v, Complex.I • v] ≤ N * b.val e z ![v, Complex.I • v]) →
      ∀ u : ℝ → FunR, ContinuousOn (fun p : X × ℝ ↦ u p.2 p.1) (K ×ˢ Ico 0 T) →
      (∀ t (ht : t ∈ Ico 0 T), ∀ x ∈ K,
        u t x ∈ Icc 0 (calabiFunction hb (hw.2.2.choose t ht) x)) →
      (∀ t ∈ Ico 0 T, ∀ x ∈ K, x ∉ interior K → u t x = 0) →
      (∀ t (ht : t ∈ Ioo 0 T), ∀ x ∈ interior K,
        let hg := hw.2.2.choose t ⟨ht.1.le,ht.2⟩
        DifferentiableAt ℝ (fun s ↦ u s x) t ∧
        deriv (fun s ↦ u s x) t - complexLaplacian hg (u t) x ≤
          A * (1 + calabiFunction hb hg x)) →
      (∀ t ∈ Ico 0 T, ∀ x ∈ K, t / (1 + t) * u t x ≤ C) ∧
      (∀ M : ℝ, 0 ≤ M → (∀ x ∈ K, u 0 x ≤ M) →
        ∀ t ∈ Ico 0 T, ∀ x ∈ K, u t x ≤ M + C) :=
  calabi_cutoff_bound hb hK hN hA

example (hb : IsKahler b) {K : Set X} (hK : IsCompact K)
    (e : Chart n X) {L : Set V} (hL : IsCompact L)
    (hs : L ⊆ e.val.target) (hin : ∀ z ∈ L, e.val.symm z ∈ K)
    {N A : ℝ} (hN : 0 < N) (hA : 0 ≤ A) :
    ∃ C : ℝ → ℝ, ∀ a : ↥(closedForms n X), IsKahler a → ∃ C₀ : ℝ, ∀ (T : ℝ)
      (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow a w T),
      (∀ t ∈ Ico 0 T, ∀ (f : Chart n X) z, z ∈ f.val.target → f.val.symm z ∈ K →
        ∀ v : V, N⁻¹ * b.val f z ![v, Complex.I • v] ≤ (w t).val f z ![v, Complex.I • v] ∧
          (w t).val f z ![v, Complex.I • v] ≤ N * b.val f z ![v, Complex.I • v]) →
      ∀ u : ℝ → FunR, ContinuousOn (fun p : X × ℝ ↦ u p.2 p.1) (K ×ˢ Ico 0 T) →
      (∀ t (ht : t ∈ Ico 0 T), ∀ x ∈ K,
        u t x ∈ Icc 0 (calabiFunction hb (hw.2.2.choose t ht) x)) →
      (∀ t ∈ Ico 0 T, ∀ x ∈ K, x ∉ interior K → u t x = 0) →
      (∀ t ∈ Ico 0 T, ∀ z ∈ L, u t (e.val.symm z) = calabiEnergy b (w t) e z) →
      (∀ t (ht : t ∈ Ioo 0 T), ∀ x ∈ interior K,
        let hg := hw.2.2.choose t ⟨ht.1.le,ht.2⟩
        DifferentiableAt ℝ (fun s ↦ u s x) t ∧
        deriv (fun s ↦ u s x) t - complexLaplacian hg (u t) x ≤
          A * (1 + calabiFunction hb hg x)) →
      ∀ t ∈ Ico 0 T, ∀ z ∈ L,
        ‖iteratedFDeriv ℝ 1 ((w t).val e) z‖ ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t → ‖iteratedFDeriv ℝ 1 ((w t).val e) z‖ ≤ C ε) :=
  chart_derivative_bound_of_calabi_cutoff_heat hb hK e hL hs hin hN hA

-- The energy evolution is still needed. With this input the estimate can
-- be used in the normalized-flow application without a midpoint bound.
example (hb : IsKahler b) (hneg : -firstChernClass b hb ∈ kahlerCone n X)
    (e : Chart n X) {L : Set V} (hL : IsCompact L) (hs : L ⊆ e.val.target)
    (hevol : ∀ D : ℝ, 0 < D → ∃ A : ℝ, 0 ≤ A ∧
      ∀ (a : ↥(closedForms n X)) (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow a w 1),
        (∀ σ ∈ Ico (0 : ℝ) 1, ∀ (f : Chart n X) y, y ∈ f.val.target → ∀ v : V,
          D⁻¹ * b.val f y ![v,Complex.I • v] ≤ (w σ).val f y ![v,Complex.I • v] ∧
          (w σ).val f y ![v,Complex.I • v] ≤ D * b.val f y ![v,Complex.I • v]) →
        ∃ u : ℝ → FunR, ContinuousOn (fun p : X × ℝ ↦ u p.2 p.1) (univ ×ˢ Ico 0 1) ∧
          (∀ t (ht : t ∈ Ico 0 1), u t = calabiFunction hb (hw.2.2.choose t ht)) ∧
          (∀ t (ht : t ∈ Ioo 0 1), ∀ x : X,
            let hg := hw.2.2.choose t ⟨ht.1.le,ht.2⟩
            DifferentiableAt ℝ (fun s ↦ u s x) t ∧
            deriv (fun s ↦ u s x) t - complexLaplacian hg (u t) x ≤
              A * (1 + calabiFunction hb hg x))) :
    ∃ C : ℝ, ∀ w, IsKahlerRicciFlowOn b w ⊤ → ∀ t : ℝ, Real.log (3/2) ≤ t →
      ∀ z ∈ L, ‖iteratedFDeriv ℝ 1 ((normalizeFlow w t).val e) z‖ ≤ C := by
  apply negative_normalized_chart_bound_of_midpoint hb hneg e 1 L hL hs
  intro _ D hD
  obtain ⟨A,hA,h⟩ := hevol D hD
  obtain ⟨C,hC⟩ := chart_derivative_bound_of_calabi_cutoff_heat hb isCompact_univ e hL hs
    (fun _ _ ↦ mem_univ _) hD hA
  refine ⟨C (1/2), ?_⟩
  intro a w hw hc z hz
  have ha := hw.2.2.choose 0 ⟨le_rfl,zero_lt_one⟩
  rw [hw.2.1] at ha
  obtain ⟨u,hcont,hu,he⟩ := h a w hw hc
  obtain ⟨_,H⟩ := hC a ha
  have ht : (1/2 : ℝ) ∈ Ico (0 : ℝ) 1 := by constructor <;> norm_num
  have hbnd (t : ℝ) (ht : t ∈ Ico 0 1) (x : X) :
      u t x ∈ Icc 0 (calabiFunction hb (hw.2.2.choose t ht) x) := by
    rw [hu t ht]
    exact ⟨calabiFunction_nonneg _ _ _,le_rfl⟩
  have heq (t : ℝ) (ht : t ∈ Ico 0 1) (y : V) (hy : y ∈ L) :
      u t (e.val.symm y) = calabiEnergy b (w t) e y := by
    rw [hu t ht, calabiFunction_apply hb _ e (hs hy)]
  exact (H 1 w hw (fun t ht f y hy _ ↦ hc t ht f y hy) u hcont (fun t ht x _ ↦ hbnd t ht x)
    (by simp) heq (fun t ht x _ ↦ he t ht x) _ ht z hz).2 _ (by norm_num) le_rfl

assert_no_sorry KAWA.calabi_cutoff_bound
assert_no_sorry KAWA.chart_derivative_bound_of_calabi_cutoff_heat
