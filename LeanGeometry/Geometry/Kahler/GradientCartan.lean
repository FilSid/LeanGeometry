module

public import LeanGeometry.Geometry.Kahler.ConeGradient
import Mathlib.Tactic.FinCases

/-! # Cartan identities for the gradient and the rotated gradient

On an arbitrary regular chart, contraction with the gradient gives twice
dᶜf. Contraction with the rotated gradient gives −df. Closedness of ω
therefore identifies both infinitesimal variations, before integrating
either field to a flow.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Complex ContinuousAlternatingMap Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The Lie derivative of ω along the real gradient is twice ddᶜf. -/
theorem gradient_cartan (hw : IsPositiveForm w) (f : FunR) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (u v : V) :
    let U := hw.chartGradient f e
    ((2 : ℝ) • ddC n X f : ↥(closedForms n X)).val e z ![u, v] =
      fderiv ℝ (w.val e) z (U z) ![u, v] + w.val e z ![fderiv ℝ U z u, v] +
        w.val e z ![u, fderiv ℝ U z v] := by
  let b := (2 : ℝ) • globalDC n X f
  have hb : b.val e =ᶠ[𝓝 z] fun y ↦ (w.val e y).curryLeft (hw.chartGradient f e y) := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    rw [chartGradient, map_smul, (hw.contraction_invertible e hy).self_apply_inverse]
    rfl
  have hc := chart_cartan_identity w b e hz
    ((hw.chartGradient_smooth f e hz).differentiableAt (by simp)) hb u v
  rw [← exteriorDerivative_apply b e hz, show b = (2 : ℝ) • globalDC n X f from rfl,
    map_smul, exteriorDerivative_globalDC] at hc
  exact hc

private theorem rotated_pairing (hw : IsPositiveForm w) (f : FunR) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (v : V) :
    w.val e z ![I • hw.chartGradient f e z, v] = -fderiv ℝ (f ∘ e.val.symm) z v := by
  obtain ⟨A, _, ha⟩ := (w.property.2.1 e z hz).2.2
  rw [← hw.chartGradient_pairing f e hz, ha, ha, star_smul, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, star_def, conj_I, neg_smul, neg_im, mul_neg]

/-- The rotated gradient is tangent to every level of its potential. -/
theorem chartGradient_rotated_zero (hw : IsPositiveForm w) (f : FunR) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    fderiv ℝ (f ∘ e.val.symm) z (I • hw.chartGradient f e z) = 0 := by
  apply neg_eq_zero.mp
  rw [← hw.rotated_pairing f e hz]
  exact (w.val e z).map_eq_zero_of_eq (i := 0) (j := 1) _ rfl (by decide)

/-- The Lie derivative of ω along the Hamiltonian field J∇f vanishes. -/
theorem rotated_gradient_cartan (hw : IsPositiveForm w) (f : FunR) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (u v : V) :
    let U := I • hw.chartGradient f e
    (0 : ℝ) = fderiv ℝ (w.val e) z (U z) ![u, v] + w.val e z ![fderiv ℝ U z u, v] +
        w.val e z ![u, fderiv ℝ U z v] := by
  intro U
  let g := -(f ∘ e.val.symm)
  let p := fun y ↦ constOfIsEmpty ℝ V (Fin 0) (g y)
  have hp : ContDiffAt ℝ ∞ p z :=
    (constOfIsEmptyLIE ℝ V ℝ (Fin 0)).contDiff.contDiffAt.comp z (smooth_in_chart f e hz).neg
  have hb : (fun y ↦ (w.val e y).curryLeft (U y)) =ᶠ[𝓝 z] extDeriv p := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    unfold p
    rw [extDeriv_constOfIsEmpty]
    refine ContinuousAlternatingMap.ext fun a ↦ ?_
    have he : a = ![a 0] := by
      funext i
      fin_cases i
      rfl
    rw [he]
    change w.val e y ![I • hw.chartGradient f e y, a 0] = fderiv ℝ g y (a 0)
    rw [show g = -(f ∘ e.val.symm) from rfl, fderiv_neg, _root_.neg_apply,
      hw.rotated_pairing f e hy]
  have hU : DifferentiableAt ℝ U z :=
    ((hw.chartGradient_smooth f e hz).differentiableAt (by simp)).const_smul I
  have hc := extDeriv_contraction_closed ((w.property.2.1 e z hz).1.differentiableAt (by simp))
    (w.property.2.1 e z hz).2.1 hU u v
  rw [hb.extDeriv_eq, extDeriv_extDeriv_apply hp (by simp)] at hc
  exact hc

end LeanGeometry.Kahler.IsPositiveForm
