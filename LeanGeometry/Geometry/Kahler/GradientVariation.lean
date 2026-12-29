module

public import LeanGeometry.Geometry.Kahler.ConeGradient
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases

/-! # Variation of the Kähler form along the gradient flow

Compute the derivative on a trajectory and two solutions of its linearized
equation in a chart. The normalization is fixed by contraction with twice
the one-form dᶜf. No compactness or global existence of the flow is needed.
-/

public section
namespace LeanGeometry.Kahler

open KAWA ContinuousAlternatingMap Filter
open scoped Manifold ContDiff Topology

private theorem hasDerivAt_curry {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (C : F →L[ℝ] E →L[ℝ] G) (D : G →L[ℝ] E →L[ℝ] ℝ)
    {A : ℝ → F} {B : F} {U V : ℝ → E} {u v : E} {t : ℝ}
    (hA : HasDerivAt A B t) (hU : HasDerivAt U u t) (hV : HasDerivAt V v t) :
    HasDerivAt (fun s ↦ D (C (A s) (U s)) (V s))
      (D (C B (U t)) (V t) + D (C (A t) u) (V t) + D (C (A t) (U t)) v) t := by
  have hC : HasDerivAt (fun s ↦ C (A s)) (C B) t := C.hasFDerivAt.comp_hasDerivAt t hA
  have hh := hC.clm_apply hU
  have hd := (D.hasFDerivAt.comp_hasDerivAt t hh).clm_apply hV
  simpa only [Function.comp_apply, map_add, _root_.add_apply] using hd

/-- Product rule for a time-dependent two-form evaluated on two
time-dependent vectors. -/
theorem hasDerivAt_two_form {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E [⋀^Fin 2]→L[ℝ] ℝ} {B : E [⋀^Fin 2]→L[ℝ] ℝ}
    {U V : ℝ → E} {u v : E} {t : ℝ}
    (hA : HasDerivAt A B t) (hU : HasDerivAt U u t) (hV : HasDerivAt V v t) :
    HasDerivAt (fun s ↦ A s ![U s, V s])
      (B ![U t, V t] + A t ![u, V t] + A t ![U t, v]) t := by
  let C := (curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := 1)).toContinuousLinearMap
  let L : (E →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) := ofSubsingletonLIE (0 : Fin 1)
  let D := L.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd := hasDerivAt_curry C D hA hU hV
  have hD (a : E [⋀^Fin 2]→L[ℝ] ℝ) (x y : E) : D (C a x) y = a ![x, y] := by
    change a (Matrix.vecCons x (fun _ : Fin 1 ↦ y)) = _
    rw [show (fun _ : Fin 1 ↦ y) = ![y] by funext i; fin_cases i; rfl]
  simpa only [hD] using hd

namespace IsPositiveForm

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "E" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, E), X; ℝ⟯

/-- The derivative of the pullback of ω along the gradient trajectory,
evaluated on two transported vectors, is the pullback of 2ddᶜf. -/
theorem hasDerivAt_pairing (hw : IsPositiveForm w) (f : FunR) (e : Chart n X)
    (γ U V : ℝ → E) {t : ℝ} (ht : γ t ∈ e.val.target)
    (hγ : HasDerivAt γ (hw.chartGradient f e (γ t)) t)
    (hU : HasDerivAt U (fderiv ℝ (hw.chartGradient f e) (γ t) (U t)) t)
    (hV : HasDerivAt V (fderiv ℝ (hw.chartGradient f e) (γ t) (V t)) t) :
    HasDerivAt (fun s ↦ w.val e (γ s) ![U s, V s])
      (2 * (ddC n X f).val e (γ t) ![U t, V t]) t := by
  let b := (2 : ℝ) • globalDC n X f
  have hb : b.val e =ᶠ[𝓝 (γ t)] fun y ↦ (w.val e y).curryLeft (hw.chartGradient f e y) := by
    filter_upwards [e.val.open_target.eventually_mem ht] with y hy
    rw [chartGradient, map_smul, (hw.contraction_invertible e hy).self_apply_inverse]
    rfl
  have hd : extDeriv (b.val e) (γ t) = (2 : ℝ) • (ddC n X f).val e (γ t) := by
    rw [← exteriorDerivative_apply b e ht, show b = (2 : ℝ) • globalDC n X f from rfl,
      map_smul, exteriorDerivative_globalDC]
    rfl
  have hcartan := chart_cartan_identity w b e ht
    ((hw.chartGradient_smooth f e ht).differentiableAt (by simp)) hb (U t) (V t)
  rw [hd, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hcartan
  rw [hcartan]
  have hA := ((w.property.2.1 e (γ t) ht).1.differentiableAt (by simp)).hasFDerivAt
  exact hasDerivAt_two_form (hA.comp_hasDerivAt t hγ) hU hV

end IsPositiveForm
end LeanGeometry.Kahler
