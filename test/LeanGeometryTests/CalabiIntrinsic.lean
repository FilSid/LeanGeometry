module

import LeanGeometry.KahlerRicciFlow.CalabiIntrinsic
import Mathlib.Util.AssertNoSorry

open KAWA Matrix Complex Set
open scoped Manifold ContDiff ENNReal Matrix.Norms.Elementwise ComplexOrder

assert_no_sorry KAWA.traceTensorSquare_le_trace_pow_three
assert_no_sorry KAWA.relativeMetricDerivative_change
assert_no_sorry KAWA.relativeMetricDerivative_adjoint
assert_no_sorry KAWA.backgroundFirstNorm
assert_no_sorry KAWA.backgroundFirstNorm_apply
assert_no_sorry KAWA.backgroundFirstNorm_frame
assert_no_sorry KAWA.backgroundFirstNorm_le
assert_no_sorry KAWA.calabiFunction_bound_of_comparison
assert_no_sorry KAWA.backgroundFirstNorm_bound_of_comparison

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

example {H G : Mat} (hH : H.PosDef) (hG : G.PosDef) (A : Fin n → Mat) :
    (traceTensorSquare H H A).re ≤
      (traceTensorSquare G G A).re * (H⁻¹ * G).trace.re ^ 3 :=
  traceTensorSquare_le_trace_pow_three hH hG A

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b g : ↥(closedForms n X)} {z : Fin n → ℂ}

noncomputable example : ↥(closedForms n X) → ↥(closedForms n X) → X → ℝ :=
  backgroundFirstNorm

example (hb : IsKahler b) (hg : IsKahler g) (e f : Chart n X)
    (hz : z ∈ e.val.target) (hx : e.val.symm z ∈ f.val.source) :
    let F := f.val ∘ e.val.symm
    let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
    relativeMetricDerivative b g e z = pullThree J (relativeMetricDerivative b g f (F z)) :=
  relativeMetricDerivative_change hb hg e f hz hx

example (e : Chart n X) (hz : z ∈ e.val.target) (k : Fin n) :
    (relativeMetricDerivative b g e z k)ᴴ =
      wirtingerBar (metricMatrix g e) z (Pi.single k 1) -
        (chernSymbol b e z k)ᴴ * metricMatrix g e z :=
  relativeMetricDerivative_adjoint b g e hz k

example (hb : IsKahler b) (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target) :
    let H := metricMatrix b e z
    let G := metricMatrix g e z
    let A := relativeMetricDerivative b g e z
    backgroundFirstNorm b g (e.val.symm z) =
      Real.sqrt (H⁻¹ * (Gᴴ * H⁻¹ * G)).trace.re +
        Real.sqrt (2 * (traceTensorSquare H H A).re) :=
  backgroundFirstNorm_apply hb hg e hz

example (hb : IsKahler b) (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target)
    {J : Mat} (hJ : IsUnit J.det) (hu : Jᴴ * metricMatrix b e z * J = 1) :
    let G := Jᴴ * metricMatrix g e z * J
    let A := pullThree J (relativeMetricDerivative b g e z)
    backgroundFirstNorm b g (e.val.symm z) =
      Real.sqrt (∑ i, ∑ j, ‖G j i‖ ^ 2) +
        Real.sqrt (∑ k, ∑ i, ∑ j, (‖A k j i‖ ^ 2 + ‖(A k)ᴴ j i‖ ^ 2)) :=
  backgroundFirstNorm_frame hb hg e hz hJ hu

example (hb : IsKahler b) (hg : IsKahler g) (x : X) :
    backgroundFirstNorm b g x ≤ metricTrace hb g x +
      Real.sqrt (2 * (calabiFunction hb hg x * metricTrace hb g x ^ 3)) :=
  backgroundFirstNorm_le hb hg x

variable {U K : Set X} {N : ℝ}

example (hb : IsKahler b) (hu : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ,
      ∀ (T : ℝ) (w : ℝ → ↥(closedForms n X)) (hw : IsKahlerRicciFlow w₀ w T),
      (∀ t ∈ Ico 0 T, ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ U →
        ∀ v : V, N⁻¹ * b.val e z ![v, I • v] ≤ (w t).val e z ![v, I • v] ∧
          (w t).val e z ![v, I • v] ≤ N * b.val e z ![v, I • v]) →
      ∀ t (ht : t ∈ Ico 0 T), ∀ x ∈ K,
        let S := calabiFunction hb (hw.2.2.choose t ht)
        t / (1 + t) * S x ≤ C ∧ S x ≤ C₀ :=
  calabiFunction_bound_of_comparison hb hu hk hku hN

example (hb : IsKahler b) (hu : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    (hN : 0 < N) :
    ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ,
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (e : Chart n X) z, z ∈ e.val.target →
        e.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val e z ![v, I • v] ≤ (w t).val e z ![v, I • v] ∧
          (w t).val e z ![v, I • v] ≤ N * b.val e z ![v, I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ x ∈ K,
        backgroundFirstNorm b (w t) x ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t → backgroundFirstNorm b (w t) x ≤ C ε) :=
  backgroundFirstNorm_bound_of_comparison hb hu hk hku hN

-- The same delayed constant bounds the derivative alone in every unitary frame.
-- It precedes the choice of initial data, terminal time, chart and frame.
example (hb : IsKahler b) (hu : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ →
      ∀ (τ : ℝ≥0∞) (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (e : Chart n X) z, z ∈ e.val.target →
        e.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val e z ![v, I • v] ≤ (w t).val e z ![v, I • v] ∧
          (w t).val e z ![v, I • v] ≤ N * b.val e z ![v, I • v]) →
      ∀ t : ℝ, ε ≤ t → ENNReal.ofReal t < τ →
      ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∈ K →
      ∀ J : Mat, IsUnit J.det → Jᴴ * metricMatrix b e z * J = 1 →
        let A := pullThree J (relativeMetricDerivative b (w t) e z)
        Real.sqrt (∑ k, ∑ i, ∑ j, (‖A k j i‖ ^ 2 + ‖(A k)ᴴ j i‖ ^ 2)) ≤ C := by
  obtain ⟨C,hC⟩ := backgroundFirstNorm_bound_of_comparison hb hu hk hku hN
  refine ⟨C ε,?_⟩
  intro w₀ h₀ τ w hw hc t he ht e z hz hx J hJ huJ
  obtain ⟨_,H⟩ := hC w₀ h₀
  have hp := hε.trans_le he
  have h := (H τ w hw hc t hp.le ht _ hx).2 ε hε he
  obtain ⟨T,_,hlt,hT⟩ := ENNReal.lt_iff_exists_real_btwn.mp ht
  have htt := (ENNReal.ofReal_lt_ofReal_iff'.mp hlt).1
  have hg := (hw T (hp.trans htt) hT.le).2.2.choose t ⟨hp.le,htt⟩
  rw [backgroundFirstNorm_frame hb hg e hz hJ huJ] at h
  exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans h
