module

public import LeanGeometry.Geometry.Kahler.ReebFlow
import LeanGeometry.Geometry.Kahler.GradientCartan
import Mathlib.Analysis.Calculus.MeanValue

/-! # Invariance of the ambient potential along the Reeb rotations -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter Set
open scoped ContDiff Manifold Topology

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The rotation identity at time zero forces invariance at every time,
also at the singular points of the ambient space. -/
theorem invariant_of_reeb (hw : IsPositiveForm w) {f : FunR}
    {j : X → Y} (hd : DenseRange j) {F : Y → ℝ} (hF : Continuous F)
    (hf : ∀ x, F (j x) = f x) {P : Flow ℂ Y} {Q : Flow ℂ X}
    (hequiv : ∀ t x, j (Q t x) = P t (j x))
    (hξ : ∀ x (e : Chart n X), x ∈ e.val.source →
      HasDerivAt (fun t : ℝ ↦ e.val (Q (t * Complex.I) x))
        (Complex.I • hw.chartGradient f e (e.val x)) 0)
    (y : Y) (s : ℝ) : F (P (s * Complex.I) y) = F y := by
  refine congrFun (hd.equalizer (hF.comp (P.continuous_toFun (s * Complex.I))) hF ?_) y
  funext x
  change F (P (s * Complex.I) (j x)) = F (j x)
  rw [← hequiv,hf,hf]
  let γ (t : ℝ) := Q (t * Complex.I) x
  have hc : Continuous γ :=
    Q.continuous (Complex.continuous_ofReal.mul continuous_const) continuous_const
  have h (t : ℝ) : HasDerivAt (fun u ↦ f (γ u)) 0 t := by
    let e := achart V (γ t)
    have hx : γ t ∈ e.val.source := mem_chart_source _ _
    have hz := e.val.map_source hx
    have ht := hξ (γ t) e hx
    have ha : HasDerivAt (fun u ↦ e.val (γ u))
        (Complex.I • hw.chartGradient f e (e.val (γ t))) t := by
      have ht' := (hasDerivAt_id' t).sub_const t
      have hh := (ht.scomp_of_eq t ht' (sub_self t).symm)
      rw [one_smul] at hh
      apply hh.congr_of_eventuallyEq
      filter_upwards with u
      change e.val (γ u) = e.val (Q (((u - t : ℝ) : ℂ) * Complex.I) (γ t))
      unfold γ
      rw [← Q.map_add, Complex.ofReal_sub, sub_mul, sub_add_cancel]
    have hb := ((smooth_in_chart f e hz).differentiableAt (by simp)).hasFDerivAt
    have hh := hb.comp_hasDerivAt t ha
    rw [hw.chartGradient_rotated_zero f e hz] at hh
    refine hh.congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.eventually (e.val.open_source.eventually_mem hx)] with u hu
    exact congrArg f (e.val.left_inv hu).symm
  have hh := is_const_of_deriv_eq_zero (fun t ↦ (h t).differentiableAt) (fun t ↦ (h t).deriv) s 0
  simpa [γ] using hh

end LeanGeometry.Kahler.IsPositiveForm
