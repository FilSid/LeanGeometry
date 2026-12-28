module

public import LeanGeometry.Geometry.Kahler.ConeGradient
import LeanGeometry.Geometry.Kahler.GradientCartan
import LeanGeometry.Geometry.Kahler.Hamilton
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Kähler potential from a Ricci-flat reference volume

On the regular locus in Xu–Zhang §4, adding the logarithm of the
reference-to-metric volume ratio to the soliton potential gives a
global Kähler potential. In a holomorphic chart the two log densities
have the same derivative along the rotated gradient if the reference
volume is infinitesimally invariant.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Complex Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Potential associated with a fixed positive reference volume. -/
@[expose] noncomputable def conePotential (hw : IsPositiveForm w) (f : FunR)
    (Ω : PositiveVolume n X) : FunR :=
  f + volumeLogRatio Ω hw.volume

/-- Chart expression in the same holomorphic frame for both densities. -/
theorem conePotential_apply (hw : IsPositiveForm w) (f : FunR) (Ω : PositiveVolume n X)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    hw.conePotential f Ω (e.val.symm z) =
      f (e.val.symm z) - Real.log (metricMatrix w e z).det.re + Real.log (Ω.density e z) := by
  change f (e.val.symm z) + volumeLogRatio Ω hw.volume (e.val.symm z) = _
  rw [volumeLogRatio_chart Ω hw.volume e hz,
    Real.log_div (Ω.positive e z hz).ne' (hw.volume.positive e z hz).ne', hw.volume_apply e hz,
    ← add_sub_assoc, add_sub_right_comm]

/-- The Ricci-flat reference volume cancels the soliton's Ricci term. -/
theorem ddC_conePotential (hw : IsPositiveForm w) (f : FunR) (Ω : PositiveVolume n X)
    (hs : hw.ricci + ddC n X f = w) (hΩ : ricciVolume Ω = 0) :
    ddC n X (hw.conePotential f Ω) = w := by
  rw [conePotential, map_add, ← ricciVolume_sub, hΩ, sub_zero (ricciVolume hw.volume),
    add_comm (ddC n X f) (ricciVolume hw.volume)]
  exact hs

/-- The potential is invariant along the rotated gradient when the
reference volume satisfies the infinitesimal invariance identity. -/
theorem conePotential_rotated_zero (hw : IsPositiveForm w) (f : FunR) (Ω : PositiveVolume n X)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (ha : DifferentiableAt ℂ (hw.chartGradient f e) z)
    (hv : let A := hw.chartGradient f e
          fderiv ℝ (fun y ↦ Real.log (Ω.density e y)) z (I • A z) =
            2 * (LinearMap.toMatrix' (fderiv ℂ A z).toLinearMap).trace.im) :
    fderiv ℝ (hw.conePotential f Ω ∘ e.val.symm) z (I • hw.chartGradient f e z) = 0 := by
  let L := fun y ↦ Real.log (metricMatrix w e y).det.re
  have he : hw.conePotential f Ω ∘ e.val.symm =ᶠ[𝓝 z]
      ((f ∘ e.val.symm) - L) + (Real.log ∘ Ω.density e) :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ hw.conePotential_apply f Ω e hy
  have hf := (smooth_in_chart f e hz).differentiableAt (by simp)
  have hl : DifferentiableAt ℝ L z :=
    ((Complex.reCLM.contDiff.contDiffAt.comp z (metricMatrix_det_contDiffAt w e hz)).log
      (hw.det_pos e hz).ne').differentiableAt (by simp)
  have ho := (volume_log_smooth Ω e hz).differentiableAt (by simp)
  rw [he.fderiv_eq, fderiv_add (hf.sub hl) ho, fderiv_sub hf hl,
    add_apply, sub_apply, hw.chartGradient_rotated_zero f e hz]
  rw [zero_sub, (hw.rotated_divergence f e hz ha).trans hv.symm]
  exact neg_add_cancel _

/-- The weighted reference volume is exactly the soliton volume,
with no normalization of either potential. -/
theorem scaleVolume_neg_conePotential (hw : IsPositiveForm w) (f : FunR)
    (Ω : PositiveVolume n X) :
    scaleVolume Ω (-(hw.conePotential f Ω)) = scaleVolume hw.volume (-f) := by
  apply volume_ext
  intro e z _
  let x := e.val.symm z
  let r := volumeLogRatio Ω hw.volume
  have h : Real.exp (r x) * hw.volume.density e z = Ω.density e z :=
    congrArg (fun Θ : PositiveVolume n X ↦ Θ.density e z) (scaleVolume_logRatio Ω hw.volume)
  change Real.exp (-(f x + r x)) * Ω.density e z = Real.exp (-(f x)) * hw.volume.density e z
  rw [← h, ← mul_assoc, ← Real.exp_add, neg_add, add_assoc, neg_add_cancel, add_zero]

end LeanGeometry.Kahler.IsPositiveForm
