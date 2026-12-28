module

public import LeanGeometry.Geometry.Kahler.ReebFlow
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # Testing a vector field in ambient coordinates

The image of a velocity under the differential of the affine embedding
specifies the velocity in any embedded smooth chart. The test does not
require prior differentiability of the original curve.
-/

public section
namespace LeanGeometry.Kahler

open Filter KAWA
open scoped ContDiff Topology Manifold

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "W" => (Fin d → ℂ)

/-- Recover a chart velocity from a derivative in ambient coordinates
by applying a holomorphic local inverse on the embedded locus. -/
theorem hasDerivAt_of_embedded {p : X → W} (e : Chart n X) {γ : ℝ → X} {t : ℝ}
    (hc : ContinuousAt γ t) (hx : γ t ∈ e.val.source)
    (hp : DifferentiableAt ℂ (p ∘ e.val.symm) (e.val (γ t)))
    (hl : ∃ l : W → V, DifferentiableAt ℂ l (p (γ t)) ∧ (l ∘ p) =ᶠ[𝓝 (γ t)] e.val)
    {v : V} (hv : HasDerivAt (p ∘ γ) (fderiv ℂ (p ∘ e.val.symm) (e.val (γ t)) v) t) :
    HasDerivAt (e.val ∘ γ) v t := by
  obtain ⟨l,hd,he⟩ := hl
  have ha := (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
    (l := l) (f := p ∘ γ) t hv
  have hz := e.val.map_source hx
  have hi : (l ∘ (p ∘ e.val.symm)) =ᶠ[𝓝 (e.val (γ t))] id := by
    have hh : Tendsto e.val.symm (𝓝 (e.val (γ t))) (𝓝 (γ t)) := by
      simpa only [e.val.left_inv hx] using (e.val.symm.continuousAt hz).tendsto
    filter_upwards [he.comp_tendsto hh,e.val.open_target.mem_nhds hz] with z h hz'
    exact h.trans (e.val.right_inv hz')
  have hd' := hd.hasFDerivAt
  have hh : HasFDerivAt l (fderiv ℂ l (p (γ t))) ((p ∘ e.val.symm) (e.val (γ t))) := by
    simpa only [Function.comp_apply,e.val.left_inv hx] using hd'
  have hf := (hh.comp (e.val (γ t)) hp.hasFDerivAt).congr_of_eventuallyEq hi.symm
  have hv' : fderiv ℂ l (p (γ t)) (fderiv ℂ (p ∘ e.val.symm) (e.val (γ t)) v) = v := by
    exact DFunLike.congr_fun (hf.unique (hasFDerivAt_id _)) v
  rw [← hv']
  exact ha.congr_of_eventuallyEq (he.symm.comp_tendsto hc)

end LeanGeometry.Kahler
