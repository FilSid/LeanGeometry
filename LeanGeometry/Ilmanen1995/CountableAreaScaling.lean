module

public import LeanGeometry.Ilmanen1995.CoareaDensity
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-! # Homotheties of countably glued material area -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Dilation multiplies the two-dimensional Gram density by the squared length factor,
including its zero extension outside the chart. -/
public theorem coareaAreaDensity_smul (F : Plane → E) (V : Set Plane) {c : ℝ} :
    coareaAreaDensity (fun z ↦ c • F z) V = ENNReal.ofReal (c ^ 2) • coareaAreaDensity F V := by
  let G (f : Plane → E) (z : Plane) :=
    Matrix.gram ℝ (fun i ↦ fderiv ℝ f z (frame i))
  have hGram (z : Plane) : G (c • F) z = c ^ 2 • G F z := by
    ext i j
    simp only [G, Matrix.gram_apply, fderiv_const_smul_field, Pi.smul_apply,
      _root_.smul_apply, real_inner_smul_left, real_inner_smul_right, Matrix.smul_apply, smul_eq_mul]
    ring
  funext z
  change coareaAreaDensity (c • F) V z = ENNReal.ofReal (c ^ 2) * coareaAreaDensity F V z
  by_cases hz : z ∈ V
  · rw [coareaAreaDensity, coareaAreaDensity, indicator_of_mem hz, indicator_of_mem hz,
      ← ENNReal.ofReal_mul (sq_nonneg c)]
    congr 1
    change Real.sqrt (G (c • F) z).det = c ^ 2 * Real.sqrt (G F z).det
    rw [hGram, Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (sq_nonneg c)]
  · simp only [coareaAreaDensity, indicator_of_notMem hz, mul_zero]

/-- The area measure assembled from the original countable material atlas scales by
the squared length factor when the immersion is dilated. The chart partition and
its multiplicity are preserved. -/
public theorem material_gramArea_sum_smul [MeasurableSpace M] (F : M → E)
    (U : ℕ → Set M) (V : ℕ → Set Plane) (p : ℕ → Plane → M) (hp : ∀ i, Measurable (p i))
    {c : ℝ} :
    let area (G : M → E) (i : ℕ) :=
      (volume.withDensity (coareaAreaDensity (G ∘ p i) (V i))).map (p i)
    (Measure.sum fun i ↦ (area (fun x ↦ c • F x) i).restrict (disjointed U i)) =
      ENNReal.ofReal (c ^ 2) • (Measure.sum fun i ↦ (area F i).restrict (disjointed U i)) := by
  dsimp only
  let area (G : M → E) (i : ℕ) :=
    (volume.withDensity (coareaAreaDensity (G ∘ p i) (V i))).map (p i)
  let k := ENNReal.ofReal (c ^ 2)
  change (Measure.sum fun i ↦ (area (fun x ↦ c • F x) i).restrict (disjointed U i)) =
    k • (Measure.sum fun i ↦ (area F i).restrict (disjointed U i))
  have hlocal (i : ℕ) : area (fun x ↦ c • F x) i = k • area F i := by
    change (volume.withDensity (coareaAreaDensity (fun z ↦ c • (F ∘ p i) z) (V i))).map (p i) = _
    rw [coareaAreaDensity_smul _ _ (c := c), withDensity_smul' _ _ ENNReal.ofReal_ne_top,
      Measure.map_smul _ (hp i).aemeasurable]
  ext1 s hs
  simp only [Measure.smul_apply, Measure.sum_apply _ hs, hlocal, Measure.restrict_smul,
    smul_eq_mul, ENNReal.tsum_mul_left]

end LeanGeometry.Ilmanen1995
