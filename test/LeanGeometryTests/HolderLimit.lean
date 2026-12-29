module

import LeanGeometry.Analysis.PDE.HolderLimit
import Mathlib.Util.AssertNoSorry

open LeanGeometry Filter
open scoped Topology ENNReal

variable {P Q : Type*} {a b : Q → P} {d w : Q → ℝ}

example (u : ℕ → ↥(holderGraph a b d)) {C : ℝ} (hu : ∀ j, ‖u j‖ ≤ C)
    (f : P → ℝ) (hf : ∀ p, Tendsto (fun j ↦ (u j).val.1 p) atTop (𝓝 (f p))) :
    ∃ v : ↥(holderGraph a b d), ∀ p, v.val.1 p = f p :=
  holderGraph.exists_of_pointwise u hu f hf

example (hw : ∀ q, d q = w q ^ 2) (u : ↥(holderGraph a b d)) :
    ∃ v : ↥(holderGraph a b w), ∀ p, v.val.1 p = u.val.1 p :=
  holderGraph.exists_half hw u

example (hw : ∀ q, d q = w q ^ 2) (u : ℕ → ↥(holderGraph a b d)) {C : ℝ}
    (hu : ∀ j, ‖u j‖ ≤ C) (v : ℕ → ↥(holderGraph a b w))
    (hv : ∀ j p, (v j).val.1 p = (u j).val.1 p)
    (hf : Tendsto (fun j ↦ (u j).val.1) atTop (𝓝 0)) : Tendsto v atTop (𝓝 0) :=
  holderGraph.tendsto_half hw u hu v hv hf

-- A uniform limit keeps the full exponent and is a norm limit at half exponent.
example (hw : ∀ q, d q = w q ^ 2) (u : ℕ → ↥(holderGraph a b d)) {C : ℝ}
    (hu : ∀ j, ‖u j‖ ≤ C) (v : ℕ → ↥(holderGraph a b w))
    (hv : ∀ j p, (v j).val.1 p = (u j).val.1 p)
    (f : lp (fun _ : P ↦ ℝ) ∞) (hf : Tendsto (fun j ↦ (u j).val.1) atTop (𝓝 f)) :
    ∃ x : ↥(holderGraph a b d), ∃ y : ↥(holderGraph a b w),
      x.val.1 = f ∧ y.val.1 = f ∧ Tendsto v atTop (𝓝 y) := by
  have hp (p : P) : Tendsto (fun j ↦ (u j).val.1 p) atTop (𝓝 (f p)) :=
    ((lp.lipschitzWith_one_eval ∞ p).continuous.tendsto f).comp hf
  obtain ⟨x, hx⟩ := holderGraph.exists_of_pointwise u hu f hp
  obtain ⟨y, hy⟩ := holderGraph.exists_half hw x
  have he : x.val.1 = f := lp.ext (funext hx)
  refine ⟨x, y, he, (lp.ext (funext hy)).trans he, ?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  apply holderGraph.tendsto_half hw (fun j ↦ u j - x) (C := C + ‖x‖)
    (fun j ↦ (norm_sub_le _ _).trans (add_le_add_left (hu j) _)) (fun j ↦ v j - y)
  · intro j p
    change (v j).val.1 p - y.val.1 p = (u j).val.1 p - x.val.1 p
    rw [hv, hy]
  · change Tendsto (fun j ↦ (u j).val.1 - x.val.1) atTop (𝓝 0)
    rw [he]
    simpa only [sub_self] using hf.sub_const f

assert_no_sorry LeanGeometry.holderGraph.exists_of_pointwise
assert_no_sorry LeanGeometry.holderGraph.exists_half
assert_no_sorry LeanGeometry.holderGraph.tendsto_half
