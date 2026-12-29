module

public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeTransition
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-! # Product Haar measure in one fixed complex splitting -/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory
open scoped ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)

/-- A complex splitting in the real Euclidean coordinate models. -/
@[expose] noncomputable def euclideanSplit {n m r : ℕ}
    (P : V(n) ≃L[ℂ] (V(m) × V(r))) : E(n) ≃L[ℝ] (E(m) × E(r)) := by
  let Q : V(n) ≃L[ℝ] (V(m) × V(r)) :=
    { toLinearEquiv := P.toLinearEquiv.restrictScalars ℝ
      continuous_toFun := P.continuous
      continuous_invFun := P.symm.continuous }
  exact ((euclideanModelEquiv n).symm.trans Q).trans
    ((euclideanModelEquiv m).prodCongr (euclideanModelEquiv r))

/-- Evaluation of the splitting in Euclidean coordinates. -/
theorem euclideanSplit_apply {n m r : ℕ} (P : V(n) ≃L[ℂ] (V(m) × V(r))) (x : E(n)) :
    euclideanSplit P x =
      (euclideanModelEquiv m (P ((euclideanModelEquiv n).symm x)).1,
       euclideanModelEquiv r (P ((euclideanModelEquiv n).symm x)).2) := rfl

/-- Evaluation of the inverse splitting in Euclidean coordinates. -/
theorem euclideanSplit_symm_apply {n m r : ℕ} (P : V(n) ≃L[ℂ] (V(m) × V(r)))
    (y : E(m) × E(r)) :
    (euclideanSplit P).symm y = euclideanModelEquiv n
      (P.symm ((euclideanModelEquiv m).symm y.1, (euclideanModelEquiv r).symm y.2)) := rfl

/-- The pushforward of Euclidean volume by a fixed splitting is a positive
finite constant times the product Euclidean measure. -/
theorem euclideanSplit_map_volume {n m r : ℕ} (P : V(n) ≃L[ℂ] (V(m) × V(r))) :
    ∃ k : ℝ, 0 < k ∧
      (volume : Measure E(n)).map (euclideanSplit P) =
        ENNReal.ofReal k • ((volume : Measure E(m)).prod (volume : Measure E(r))) := by
  let L := euclideanSplit P
  let μ := (volume : Measure E(n)).map L
  let ν : Measure (E(m) × E(r)) := (volume : Measure E(m)).prod (volume : Measure E(r))
  let k := μ.addHaarScalarFactor ν
  have hk : 0 < (k : ℝ) := by
    exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν
  refine ⟨(k : ℝ),hk,?_⟩
  have h := Measure.isAddLeftInvariant_eq_smul μ ν
  simpa only [ENNReal.ofReal_coe_nnreal, Measure.coe_nnreal_smul] using h

/-- Tonelli in the fixed splitting, with the same positive Haar factor for
every nonnegative measurable integrand. -/
theorem euclideanSplit_lintegral {n m r : ℕ} (P : V(n) ≃L[ℂ] (V(m) × V(r))) :
    ∃ k : ℝ, 0 < k ∧
      (volume : Measure E(n)).map (euclideanSplit P) =
        ENNReal.ofReal k • ((volume : Measure E(m)).prod (volume : Measure E(r))) ∧
      ∀ G : E(m) × E(r) → ℝ≥0∞, Measurable G →
        (∫⁻ x, G (euclideanSplit P x) ∂volume) = ENNReal.ofReal k *
          ∫⁻ y, ∫⁻ v, G (y,v) ∂volume ∂volume := by
  obtain ⟨k,hk,hmap⟩ := euclideanSplit_map_volume P
  refine ⟨k,hk,hmap,fun G hG ↦ ?_⟩
  rw [← lintegral_map hG (euclideanSplit P).continuous.measurable, hmap,
    lintegral_smul_measure, lintegral_prod _ hG.aemeasurable]
  rfl

end LeanGeometry.Kahler
