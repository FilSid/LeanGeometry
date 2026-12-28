module

public import LeanGeometry.Bridges.Kahler.WeightedCompact
import LeanGeometry.Geometry.Kahler.PotentialCutoff
import LeanGeometry.Geometry.Kahler.DriftContinuity
import LeanGeometry.Analysis.IntegralBound
import Mathlib.Tactic.Ring

/-! # A one-sided flux principle for weighted gradients

The divergence theorem on compactly supported tests also controls
fields on the whole manifold. Only the negative parts of the inward
source and the outward flux need to be integrable. No volume growth
bound or completeness is required.
-/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory Filter
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The negative weighted divergence of W ∇p is integrable and has nonpositive
integral if it and the flux across sublevels of F have integrable negative parts. -/
theorem IsPositiveForm.integrable_neg_divergence (hw : IsPositiveForm w)
    (f F W p : FunR) (hF : ∀ t, IsCompact {x | F x ≤ t})
    (hH : Integrable (fun x ↦ min (-(W x * hw.driftLaplacian f p x +
      hw.gradientPair W p x)) 0) (hw.weightedVolume f))
    (hG : Integrable (fun x ↦ min (W x * hw.gradientPair F p x) 0) (hw.weightedVolume f)) :
    Integrable (fun x ↦ -(W x * hw.driftLaplacian f p x + hw.gradientPair W p x))
      (hw.weightedVolume f) ∧
    (∫ x, -(W x * hw.driftLaplacian f p x + hw.gradientPair W p x)
      ∂(hw.weightedVolume f)) ≤ 0 := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let μ := hw.weightedVolume f
  let _ : IsFiniteMeasureOnCompacts μ := hw.weightedVolume_isFiniteMeasureOnCompacts f
  let H := fun x ↦ -(W x * hw.driftLaplacian f p x + hw.gradientPair W p x)
  let G := fun x ↦ W x * hw.gradientPair F p x
  obtain ⟨C,hC,hχ⟩ := hw.exists_potential_cutoffs F hF
  choose χ δ hc hr hi ho hd hp using fun j : ℕ ↦ hχ (j + 1) (by positivity)
  let J := fun j x ↦ -((χ j * W) x * hw.driftLaplacian f p x +
    hw.gradientPair (χ j * W) p x)
  have hs (j : ℕ) : HasCompactSupport (χ j * W) := (hc j).mul_right (f' := ⇑W)
  have he (j : ℕ) (x : X) : J j x = χ j x * H x + δ j x * G x := by
    dsimp only [J,H,G]
    rw [hw.gradientPair_mul_left,hp]
    change -(χ j x * W x * _ + _) = _
    ring
  refine integrable_of_tendsto_of_integral_le (μ := μ) (f := J)
    (fun j ↦ (hw.integrable_drift_test f p _ (hs j)).neg)
    (hH.add (hG.const_mul C)) ?_ ?_ ?_
  · intro j
    refine ae_of_all _ fun x ↦ ?_
    rw [he]
    apply add_le_add
    · have h := mul_le_mul_of_nonpos_right (hr j x).2 (min_le_right (H x) 0)
      rw [one_mul] at h
      exact le_trans h
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (hr j x).1)
    · have hd' : δ j x ≤ C := (hd j x).2.1.trans
        (div_le_self hC (by simp))
      exact le_trans (mul_le_mul_of_nonpos_right hd' (min_le_right _ _))
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (hd j x).1)
  · intro j
    dsimp only [J,μ]
    rw [integral_neg,hw.integral_driftLaplacian f p _ (hs j),neg_zero]
  · refine ae_of_all _ fun x ↦ ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (F x))] with j hj
    have hx : F x < j + 1 := lt_trans hj (lt_add_one _)
    rw [he, hi j x hx.le,(hd j x).2.2 (Or.inl hx),zero_mul,add_zero,one_mul]

end LeanGeometry.Kahler
