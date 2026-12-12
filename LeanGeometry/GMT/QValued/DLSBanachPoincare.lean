module

public import LeanGeometry.GMT.QValued.Sobolev
import LeanGeometry.GMT.QValued.DLSBanachProbe
import LeanGeometry.GMT.QValued.DLSBanachWeight
import LeanGeometry.GMT.QValued.IntrinsicEnergy

/-! # Weighted ball estimate for Q-valued maps

De Lellis–Spadaro, *Q-valued functions revisited*, Lemma 4.11, (4.17).
The norm of the intrinsic derivative is the square root of the sum of
the squared least partial majorants. The same majorants work for every
pole in the ball. The coefficient obtained here is independent of the
target dimension and the multiplicity.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal
attribute [local instance] matchingMetric

variable {m Q : ℕ} {E : Type*} [NormedAddCommGroup E] {K : ℝ≥0} {p r : ℝ}
    {c z : Source m} {f : Source m → Sym E Q} {b : Fin m → Source m → ℝ}

/-- Formula (4.17), for any choice of representatives of the least derivative
bounds. The second component is the estimate with an explicit coefficient. -/
theorem IsLeastSobolevBound.riesz_bound
    (hb : IsLeastSobolevBound (ball c r) (ENNReal.ofReal p) f b)
    (hl : LipschitzOnWith K f (ball c r)) (hp : 1 ≤ p) (hm : p < m) (hz : z ∈ ball c r) :
    IntegrableOn (fun x => (Real.sqrt (∑ j, (b j x)^2)) ^ p * ‖x-z‖ ^ (1 - (m : ℝ)))
      (ball c r) ∧
    ∫ x in ball c r, matchingDist (f x) (f z) ^ p ≤
      (2 : ℝ) ^ (p + m - 1) / (m - 1) * r ^ (p + m - 1) *
        ∫ x in ball c r, (Real.sqrt (∑ j, (b j x)^2)) ^ p * ‖x-z‖ ^ (1 - (m : ℝ)) := by
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  obtain ⟨u,hu,he,hg⟩ := hb.1.lipschitz_probe_gradient hp' isOpen_ball isBounded_ball hl (f z)
  let w (x : Source m) := Real.sqrt (∑ j, (b j x)^2)
  have hw : AEStronglyMeasurable w (volume.restrict (ball c r)) :=
    (Finset.aemeasurable_fun_sum Finset.univ
      (fun j _ => (hb.1.1 j).1.aemeasurable.pow_const 2)).sqrt.aestronglyMeasurable
  let L := Real.sqrt (∑ _j : Fin m, (K : ℝ)^2)
  have hbound : ∀ᵐ x ∂volume.restrict (ball c r), ‖fderiv ℝ u x‖ ≤ w x ∧ w x ≤ L := by
    filter_upwards [hg,ae_all_iff.mpr (fun j => (hb.1.1 j).2),
      ae_all_iff.mpr (hb.le_lipschitzOn isBounded_ball hl)] with x hx hn hK
    refine ⟨hx,Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)⟩
    exact pow_le_pow_left₀ (hn j) (hK j) 2
  have hw' : (fun x => (Real.sqrt (∑ j, (b j x)^2)) ^ p * ‖x-z‖ ^ (1 - (m : ℝ))) =
      (fun x => ‖z-x‖ ^ (1 - (m : ℝ)) * w x ^ p) := by
    funext x
    rw [norm_sub_rev,mul_comm]
  have he' : ∫ x in ball c r, matchingDist (f x) (f z) ^ p =
      ∫ x in ball c r, |u x - u z| ^ p := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hn : 0 ≤ matchingDist (f x) (f z) := dist_nonneg (x := f x) (y := f z)
    rw [← he hx,← he hz]
    simp only [matchingDist_self,sub_zero,abs_of_nonneg hn]
  rw [hw',he']
  exact ⟨dls_riesz_weight_integrable (zero_le_one.trans hp) hz hw (L := L)
    (hbound.mono fun _ hx => ⟨(norm_nonneg _).trans hx.1,hx.2⟩),
    dls_scalar_riesz_bound hp hm hz hu hw hbound⟩

/-- DLS Lemma 4.11. The constant is chosen before the radius, the center,
the map and its Lipschitz constant, and the pole z is arbitrary in the ball. -/
theorem dls_lemma_4_11 (m : ℕ) {p : ℝ} (hp : 1 ≤ p) (hm : p < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ), 0 < r → ∀ (c : Source m) (Q : ℕ) (K : ℝ≥0)
      (f : Source m → Sym E Q), MemMetricSobolev (ball c r) (ENNReal.ofReal p) f →
      LipschitzOnWith K f (ball c r) → ∃ b, IsLeastSobolevBound (ball c r) (ENNReal.ofReal p) f b ∧
      ∀ z ∈ ball c r, ∫ x in ball c r, matchingDist (f x) (f z) ^ p ≤
        C * r ^ (p + m - 1) * ∫ x in ball c r,
          (Real.sqrt (∑ j, (b j x)^2)) ^ p * ‖x-z‖ ^ (1 - (m : ℝ)) := by
  have hm' := sub_pos.mpr (hp.trans_lt hm)
  refine ⟨(2 : ℝ) ^ (p + m - 1) / (m - 1),by positivity,?_⟩
  intro r _ c Q K f hf hl
  obtain ⟨b,hb⟩ := hf.exists_least_bound isOpen_ball isBounded_ball
  exact ⟨b,hb,fun _ hz => (hb.riesz_bound hl hp hm hz).2⟩

end LeanGeometry.QValued
