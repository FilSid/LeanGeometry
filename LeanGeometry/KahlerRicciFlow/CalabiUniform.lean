module

public import LeanGeometry.KahlerRicciFlow.CalabiBackgroundBound
public import LeanGeometry.KahlerRicciFlow.CalabiFirst
import all LeanGeometry.KahlerRicciFlow.FlowClass
import LeanGeometry.KahlerRicciFlow.ShiftJets
import Mathlib.Tactic.Linarith

/-!
# Uniform Calabi evolution and the first derivative estimate

Tosatti, KAWA Theorem 3.11, p. 23, first derivatives for global flows.
The local comparison gives the background bound in one chart from a
fixed finite cover. Only scalar quantities are transported between charts.
The common dissipation is chosen at the point in the chart of the cover.
-/

public section
namespace KAWA
open Matrix Complex Set Filter
open scoped Manifold ContDiff ENNReal Topology ComplexOrder MatrixOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

private theorem energy_deriv_eq {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)}
    {t T : ℝ} (hw : IsKahlerRicciFlow w₀ w T) (ht : t ∈ Ioo 0 T)
    (hb : IsKahler b) {x : X} (j e : Chart n X) (hj : x ∈ j.val.source)
    (he : x ∈ e.val.source) :
    deriv (fun s ↦ calabiEnergy b (w s) j (j.val x)) t =
      deriv (fun s ↦ calabiEnergy b (w s) e (e.val x)) t := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ico_mem_nhds ht.1 ht.2] with s hs
  have hg := hw.2.2.choose s hs
  rw [← calabiFunction_apply hb hg j (j.val.map_source hj),
    ← calabiFunction_apply hb hg e (e.val.map_source he),
    j.val.left_inv hj, e.val.left_inv he]

/-- A pointwise two-sided comparison yields simultaneous gradient and
heat bounds. The coefficient depends only on the background and the
comparison factor. The same dissipation works in every chart at x. -/
theorem exists_calabi_evolution_of_comparison (hb : IsKahler b) {N : ℝ} (hN : 0 < N) :
    ∃ A : ℝ, 0 < A ∧ ∀ {w₀ : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)} {T t : ℝ},
      IsKahlerRicciFlow w₀ w T → t ∈ Ioo 0 T → ∀ (hg : IsKahler (w t)) (x : X),
      (∀ j : Chart n X, x ∈ j.val.source → ∀ v : V,
        N⁻¹ * b.val j (j.val x) ![v, I • v] ≤ (w t).val j (j.val x) ![v, I • v] ∧
        (w t).val j (j.val x) ![v, I • v] ≤ N * b.val j (j.val x) ![v, I • v]) →
      let S := calabiFunction hb hg
      ∃ Y : ℝ, 0 ≤ Y ∧ gradientNormSq hg S x ≤ 2 * S x * Y ∧
        ∀ j : Chart n X, x ∈ j.val.source →
          deriv (fun s ↦ calabiEnergy b (w s) j (j.val x)) t -
            complexLaplacian hg S x ≤ A * (1 + S x) - Y := by
  obtain ⟨s,e,K,hK,hcov⟩ := exists_compact_chart_cover n X
  choose A hA hbound using fun i ↦
    exists_background_contraction_bound hb (e i) (hK i).1 (hK i).2 hN
  have hsum : 0 ≤ ∑ i ∈ s, A i := Finset.sum_nonneg fun i _ ↦ (hA i).le
  refine ⟨(∑ i ∈ s, A i) + 1, by positivity, ?_⟩
  intro w₀ w T t hw ht hg x hc S
  obtain ⟨i,hi,hx,hz⟩ := hcov x
  have hz' := (e i).val.map_source hx
  have hp := metricMatrix_posDef hg (e i) hz'
  obtain ⟨P,_,hP⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.mp hp.inv.isStrictlyPositive
  rw [star_eq_conjTranspose] at hP
  have hgrad := gradientNormSq_calabiFunction_le hb hg (e i) hz' hP
  have hheat := hw.calabi_heat_le_background ht hb hg (e i) hz' hP
  have hB := hbound i (w t) hg _ (interior_subset hz) (hc (e i) hx)
  rw [← calabiFunction_apply hb hg (e i) hz'] at hB
  rw [(e i).val.left_inv hx] at hgrad hheat hB
  refine ⟨_, calabiDissipation_nonneg hg (e i) hz' P, hgrad, ?_⟩
  intro j hj
  rw [energy_deriv_eq hw ht hb j (e i) hj hx]
  have hA' : A i ≤ ∑ l ∈ s, A l := Finset.single_le_sum (fun l _ ↦ (hA l).le) hi
  have hcomp := hB.trans (mul_le_mul_of_nonneg_right hA'
    (add_nonneg zero_le_one (calabiFunction_nonneg hb hg x)))
  refine hheat.trans (sub_le_sub ?_ le_rfl)
  unfold S
  linarith only [hcomp]

/-- The first coordinate derivative is uniformly bounded up to any endpoint,
including infinity. For positive delay the constant is fixed before the
initial metric and works for every flow with the same local comparison. -/
theorem chart_derivative_bound_of_comparison (hb : IsKahler b)
    {U : Set X} (hU : IsOpen U) (e : Chart n X) {L : Set V} (hL : IsCompact L)
    (hs : L ⊆ e.val.target) (hin : ∀ z ∈ L, e.val.symm z ∈ U)
    {N : ℝ} (hN : 0 < N) :
    ∃ C : ℝ → ℝ, ∀ w₀ : ↥(closedForms n X), IsKahler w₀ → ∃ C₀ : ℝ, ∀ (τ : ℝ≥0∞)
      (w : ℝ → ↥(closedForms n X)), IsKahlerRicciFlowOn w₀ w τ →
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ (j : Chart n X) z, z ∈ j.val.target →
        j.val.symm z ∈ U → ∀ v : V,
          N⁻¹ * b.val j z ![v, Complex.I • v] ≤ (w t).val j z ![v, Complex.I • v] ∧
          (w t).val j z ![v, Complex.I • v] ≤ N * b.val j z ![v, Complex.I • v]) →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < τ → ∀ z ∈ L,
        ‖iteratedFDeriv ℝ 1 ((w t).val e) z‖ ≤ C₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ t → ‖iteratedFDeriv ℝ 1 ((w t).val e) z‖ ≤ C ε) := by
  obtain ⟨A,hA,H₀⟩ := exists_calabi_evolution_of_comparison hb hN
  obtain ⟨C,hC⟩ := chart_derivative_bound_of_calabi_evolution hb hU e hL hs hin hN hA.le
  refine ⟨C,fun a ha ↦ ?_⟩
  obtain ⟨C₀,H⟩ := hC a ha
  refine ⟨C₀,?_⟩
  intro τ w hw hc t ht ht'
  obtain ⟨T,htT,hT⟩ := IsKahlerRicciFlowOn.finite_interval ht ht'
  have hlt {s : ℝ} (h : s ∈ Ico 0 T) : ENNReal.ofReal s < τ :=
    (ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt htT.2)).mpr h.2 |>.trans_le hT
  have hf := hw T (ht.trans_lt htT.2) hT
  refine H T w hf (fun s h ↦ hc s h.1 (hlt h)) ?_ t htT
  intro r hr x hx
  have hrt : r ∈ Ico 0 T := ⟨hr.1.le,hr.2⟩
  have hg := hf.2.2.choose r hrt
  obtain ⟨Y,hY,hgrad,hheat⟩ := H₀ hf hr hg x (fun j hj ↦
    hc r hrt.1 (hlt hrt) j _ (j.val.map_source hj) ((j.val.left_inv hj).symm ▸ hx))
  refine ⟨Y,?_,hheat _ (mem_chart_source _ _)⟩
  exact hgrad.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) zero_le_two) hY)

end KAWA
