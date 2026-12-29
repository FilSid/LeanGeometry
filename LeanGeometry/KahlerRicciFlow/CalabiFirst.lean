module

public import LeanGeometry.KahlerRicciFlow.CalabiCutoff
public import LeanGeometry.KahlerRicciFlow.CalabiKato
public import LeanGeometry.KahlerRicciFlow.FlowClass
import all LeanGeometry.KahlerRicciFlow.FlowClass

/-!
# A first derivative bound from the uncut Calabi heat inequality

KAWA Theorem 3.11, first-order chart estimate for global solutions.
The proof allows an infinite endpoint. Only the comparison and the heat
inequality on the open set are used. The Kato estimate is derived using
the same inverse-metric factor that occurs in the heat inequality.
-/

public section
namespace KAWA
open Matrix Set
open scoped Manifold ContDiff ENNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- One delayed bound works for all initial data. Both bounds are uniform
in the endpoint, which may be infinite. The remaining evolution input
is a scalar inequality for the raw energy with a specified dissipation. -/
theorem chart_derivative_bound_of_calabi_heat (hb : IsKahler b)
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
        (∀ ε : ℝ, 0 < ε → ε ≤ t → ‖iteratedFDeriv ℝ 1 ((w t).val e) z‖ ≤ C ε) := by
  obtain ⟨C,hC⟩ := chart_derivative_bound_of_calabi_evolution hb hU e hL hs hin hN hA
  refine ⟨C,fun a ha ↦ ?_⟩
  obtain ⟨C₀,H⟩ := hC a ha
  refine ⟨C₀,?_⟩
  intro τ w hw hc he t ht ht'
  obtain ⟨T,htT,hT⟩ := IsKahlerRicciFlowOn.finite_interval ht ht'
  have hlt {s : ℝ} (h : s ∈ Ico 0 T) : ENNReal.ofReal s < τ :=
    (ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt htT.2)).mpr h.2 |>.trans_le hT
  have hf := hw T (ht.trans_lt htT.2) hT
  refine H T w hf (fun s h ↦ hc s h.1 (hlt h)) ?_ t htT
  intro s hs x hx
  have h : s ∈ Ico 0 T := ⟨hs.1.le,hs.2⟩
  have hg := hf.2.2.choose s h
  let j : Chart n X := ⟨chartAt V x, chart_mem_atlas _ _⟩
  have hj : x ∈ j.val.source := mem_chart_source _ _
  have hz := j.val.map_source hj
  obtain ⟨P,hP,hheat⟩ := he s hs.1 (hlt h) hg x hx
  refine ⟨calabiDissipation b (w s) j (j.val x) P,?_,hheat⟩
  have hk := gradientNormSq_calabiFunction_le hb hg j hz (P := P) hP
  rw [j.val.left_inv hj] at hk
  exact hk.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) zero_le_two) (calabiDissipation_nonneg hg j hz P))

end KAWA
