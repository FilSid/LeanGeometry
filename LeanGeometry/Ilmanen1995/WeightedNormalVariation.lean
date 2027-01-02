module

public import LeanGeometry.Ilmanen1995.MaterialSheetLimits
import LeanGeometry.Ilmanen1995.MaterialNormalVariation
public import LeanGeometry.Ilmanen1995.GaussianBlowupSelection
import LeanGeometry.Ilmanen1995.VagueCurvatureBudget
import all LeanGeometry.Ilmanen1995.RadialExcess
import Mathlib.Tactic.Positivity

/-! # Weighted normal variation on a single limiting sheet

The labeled pieces converge as marked measures. A strict curvature
budget on a compact set transfers to the same set on the original slices.
This argument requires no tangent identification between different sheets.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (ℝ × ℝ) M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T : ℝ} {k t : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν Λ : Measure E} [Λ.Regular] {C : ℝ} {B : ℝ → ℝ}
    {p₀ p : E} {s R β : ℝ} {m : ℕ} {V : Fin m → Measure (SurfaceVarifoldPoint E)}

omit [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M] in
/-- Pass a compactly supported test estimate from closed material pieces to
their individual limits, paying the whole curvature budget on the given set. -/
public theorem HasMaterialSheetLimits.integral_le_of_curvature_budget
    (h : HasMaterialSheetLimits S p₀ s V)
    (hconv : VagueMeasureTendsto (fun n ↦ (S n).curvatureEnergyMeasure) atTop Λ)
    (j : Fin m) {K : Set E} (hk : IsCompact K) (hsmall : Λ K < ENNReal.ofReal β)
    {f : SurfaceVarifoldPoint E → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ n (A : Set M), IsClosed A → IsOpen (A ∩ (S n).position ⁻¹' ball p₀ s) →
      (∫ q, f q ∂((S n).partVarifold A)) ≤ c * (S n).curvatureEnergyMeasure.real K) :
    (∫ q, f q ∂(V j)) ≤ c * β := by
  obtain ⟨φ, A, hφ, hA, hv⟩ := h
  let (n : ℕ) : IsFiniteMeasureOnCompacts (S n).curvatureEnergyMeasure :=
    (S n).isFiniteMeasureOnCompacts_curvatureEnergyMeasure
  have hΛ := hconv.eventually_measure_compact_lt hk hsmall
  apply le_of_tendsto (hv j f hf hs)
  filter_upwards [hφ.tendsto_atTop.eventually hΛ] with n hn
  exact (hb (φ n) _ (hA n j).1 (hA n j).2).trans
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_lt_of_lt_ofReal hn).le hc)

/-- The weighted normal estimate retains the same constant for every label,
even if different labels have overlapping geometric supports. -/
public theorem HasMaterialSheetLimits.weighted_normal_variation_le
    (h : HasMaterialSheetLimits S p₀ s V)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W ν Λ C B)
    (j : Fin m) (hR : 0 < R) (hsub : ball p R ⊆ ball p₀ s)
    (hsmall : Λ (closedBall p R) < ENNReal.ofReal β) :
    ∀ (Y : E → E) (w : E → ℝ), ContDiff ℝ 1 Y → Continuous w →
      HasCompactSupport Y → HasCompactSupport w → tsupport Y ⊆ ball p R → tsupport w ⊆ ball p R →
      (∀ x, 0 ≤ w x) → (∀ x, ‖Y x‖ ≤ w x * ‖x-p‖) → (∀ x, w x * ‖x-p‖^4 ≤ R) →
      (∫ q, ‖(q.1-p)-q.2.val (q.1-p)‖^2 *
        (surfaceVarifoldDivergence Y q - w q.1 / 4) ∂(V j)) ≤ 1156 * R * β := by
  intro Y w hd hc hy hw hsy hsw h0 h1 h2
  refine h.integral_le_of_curvature_budget hsel.1.2.2.2.2.2.2.1 j
    (isCompact_closedBall _ _) hsmall ?_ ?_ (by positivity) ?_
  · exact (radialSq_cont p).mul
      ((continuous_surfaceVarifoldDivergence hd).sub ((hc.comp continuous_fst).div_const _))
  · apply compactSupport_of_zero_outside
      (isProperMap_fst_of_compactSpace.isCompact_preimage (isCompact_closedBall p R))
    intro q hq
    have hn : q.1 ∉ ball p R := fun h ↦ hq (ball_subset_closedBall h)
    have hy' : q.1 ∉ tsupport Y := fun h ↦ hn (hsy h)
    have hw' : w q.1 = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hn (hsw h))
    simp only [surfaceVarifoldDivergence_eq_zero_of_notMem_tsupport hy', hw',
      zero_div, sub_zero, mul_zero]
  intro n A ha ho
  exact (S n).weighted_normal_variation_le (hsel.1.2.2.2.1 n).2.2.2.2.2.1 ha ho hR hsub
    Y w hd hc hy hw hsy hsw h0 h1 h2

end LeanGeometry.Ilmanen1995
