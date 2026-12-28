module

public import LeanGeometry.Geometry.Kahler.GradientPairing
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Scalar composition in the real gradient pairing -/

public section
namespace LeanGeometry.Kahler

open KAWA Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The chain rule for a gradient pairing needs the scalar composition
only as a germ at the point in question. -/
theorem IsPositiveForm.gradientPair_comp_left (hw : IsPositiveForm w) (f r T : FunR)
    {g : ℝ → ℝ} {d : ℝ} {x : X} (he : ⇑T =ᶠ[𝓝 x] g ∘ f) (h : HasDerivAt g d (f x)) :
    hw.gradientPair T r x = d * hw.gradientPair f r x := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have hg : HasDerivAt g d ((f ∘ e.val.symm) (e.val x)) := by
    rwa [Function.comp_apply, e.val.left_inv hx]
  have hd := hg.comp_hasFDerivAt (e.val x)
    ((smooth_in_chart f e hz).differentiableAt (by simp)).hasFDerivAt
  have ht : Tendsto e.val.symm (𝓝 (e.val x)) (𝓝 x) := by
    simpa only [e.val.left_inv hx] using (e.val.continuousAt_symm hz).tendsto
  change fderiv ℝ (T ∘ e.val.symm) (e.val x) (hw.chartGradient r e (e.val x)) = _
  rw [(he.comp_tendsto ht).fderiv_eq]
  exact DFunLike.congr_fun hd.fderiv _

end LeanGeometry.Kahler
