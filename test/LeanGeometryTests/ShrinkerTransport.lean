module

import LeanGeometry.Geometry.Kahler.LocalGradientTransport
import LeanGeometry.Geometry.Kahler.GradientVariation
import Mathlib.Util.AssertNoSorry

/-! One interval and one transport work for every initial direction. -/

open LeanGeometry.Kahler KAWA Complex Set
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f : FunR) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (ha : ContDiffAt ℂ ω (hw.chartGradient f e) z) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ (γ : ℝ → V) (T : ℝ → V →L[ℂ] V),
      γ 0 = z ∧ T 0 = ContinuousLinearMap.id ℂ V ∧ ∀ t ∈ Ioo (-ε) ε,
        γ t ∈ e.val.target ∧ HasDerivAt γ (hw.chartGradient f e (γ t)) t ∧
        ∀ v, HasDerivAt (fun s ↦ w.val e (γ s) ![T s v, I • T s v])
          (2 * (ddC n X f).val e (γ t) ![T t v, I • T t v]) t := by
  obtain ⟨ε, hε, γ, T, hγ, hT, h⟩ := hw.exists_local_gradient_transport f e hz ha
  refine ⟨ε, hε, γ, T, hγ, hT, ?_⟩
  intro t ht
  obtain ⟨he, hd, hV⟩ := h t ht
  refine ⟨he, hd, fun v ↦ ?_⟩
  simpa only [map_smul] using hw.hasDerivAt_pairing f e γ
    (fun s ↦ T s v) (fun s ↦ T s (I • v)) he hd (hV v) (hV (I • v))

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_local_gradient_transport
