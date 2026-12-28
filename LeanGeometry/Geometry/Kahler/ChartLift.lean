module

public import LeanGeometry.Geometry.Complex.ClosedForms
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Holomorphic coordinate lifts for an immersion

A left inverse to the differential selects a linear projection onto
the chart dimension. Invert the projected map locally to recover the
chart as the restriction of an ambient holomorphic function.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter
open scoped ContDiff Topology

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "W" => (Fin d → ℂ)

private theorem local_left_inverse {F : V → W} {z : V}
    (hF : ContDiffAt ℂ ω F z) (hi : Function.Injective (fderiv ℂ F z)) :
    ∃ l : W → V, ContDiffAt ℂ ω l (F z) ∧ (l ∘ F) =ᶠ[𝓝 z] id := by
  obtain ⟨g, hg⟩ := (fderiv ℂ F z).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let L := g.toContinuousLinearMap
  let A := ContinuousLinearEquiv.refl ℂ V
  have hL : L.comp (fderiv ℂ F z) = (A : V →L[ℂ] V) :=
    ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun hg v
  have h : ContDiffAt ℂ ω (L ∘ F) z := L.contDiff.contDiffAt.comp z hF
  have hd : HasFDerivAt (L ∘ F) (A : V →L[ℂ] V) z := by
    rw [← hL]
    exact L.hasFDerivAt.comp z (hF.differentiableAt (by simp)).hasFDerivAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let G := h.localInverse hd hn
  have hG : ContDiffAt ℂ ω G (L (F z)) := h.to_localInverse hd hn
  exact ⟨G ∘ L, hG.comp _ L.contDiff.contDiffAt, (h.hasStrictFDerivAt hd hn).eventually_left_inverse⟩

/-- The chart lifts holomorphically to the ambient space near a point
if and only if the coordinate differential there is injective. -/
theorem chartLift_iff_injective_fderiv (p : X → W) (e : Chart n X) {x : X}
    (hx : x ∈ e.val.source) (hp : ContDiffAt ℂ ω (p ∘ e.val.symm) (e.val x)) :
    (∃ l : W → V, ContDiffAt ℂ ω l (p x) ∧ (l ∘ p) =ᶠ[𝓝 x] e.val) ↔
      Function.Injective (fderiv ℂ (p ∘ e.val.symm) (e.val x)) := by
  have hz := e.val.map_source hx
  have he : (p ∘ e.val.symm) (e.val x) = p x := congrArg p (e.val.left_inv hx)
  constructor
  · rintro ⟨l, hl, h⟩
    have hs : Tendsto e.val.symm (𝓝 (e.val x)) (𝓝 x) := by
      simpa only [e.val.left_inv hx] using (e.val.symm.continuousAt hz).tendsto
    have hid : l ∘ (p ∘ e.val.symm) =ᶠ[𝓝 (e.val x)] id := by
      filter_upwards [h.comp_tendsto hs, e.val.open_target.mem_nhds hz] with y hy hy'
      exact hy.trans (e.val.right_inv hy')
    rw [← he] at hl
    have hd := ((hl.differentiableAt (by simp)).hasFDerivAt.comp (e.val x)
      (hp.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hid.symm
    have hleft : Function.LeftInverse (fderiv ℂ l ((p ∘ e.val.symm) (e.val x)))
        (fderiv ℂ (p ∘ e.val.symm) (e.val x)) :=
      fun v ↦ DFunLike.congr_fun (hd.unique (hasFDerivAt_id _)) v
    exact hleft.injective
  · intro hi
    obtain ⟨l, hl, h⟩ := local_left_inverse hp hi
    refine ⟨l, he ▸ hl, ?_⟩
    filter_upwards [(e.val.continuousAt hx).tendsto.eventually h,
      e.val.open_source.mem_nhds hx] with y hy hy'
    simpa only [Function.comp_apply, e.val.left_inv hy', id_eq] using hy

end LeanGeometry.Kahler
